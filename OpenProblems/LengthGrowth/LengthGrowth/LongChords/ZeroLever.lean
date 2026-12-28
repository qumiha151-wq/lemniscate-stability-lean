import LengthGrowth.LongChords.ZeroFiber

/-! # A bounded return primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

theorem int_le_ae (o : a≤b) (p : IntervalIntegrable f volume a b)
    (q : IntervalIntegrable g volume a b)
    (v : ∀ᵐ x ∂volume.restrict (Ioc a b),f x≤g x) :
    (∫ x in a..b,f x)≤∫ x in a..b,g x := by
  simp only [intervalIntegral.integral_of_le o]
  exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le o).mp p)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le o).mp q) v

theorem extend_ac (c : Continuous f) (p : Periodic f) (j : Continuous g)
    (z : ∀ x,g x≤0 → f x=0)
    (b' : ∀ a b,IntervalIntegrable V volume a b) (i : ∀ x,0≤V x)
    (u : ∀ a b,a≤b → (∀ x∈Icc a b,0<g x) → AbsolutelyContinuousOnInterval f a b)
    (v : ∀ a b : ℝ,a≤b → ∀ᵐ x ∂volume.restrict (Ioc a b),0<g x → |deriv f x|≤V x) (s t : ℝ) :
    AbsolutelyContinuousOnInterval f s t := by
  apply loop_ac p
  have r (a b) : prim V b-prim V a=∫ x in a..b,V x :=
    intervalIntegral.integral_interval_sub_left (b' 0 b) (b' 0 a)
  have l : Increment (prim V) f := by
    apply cross_zero c j z
    · intro a _ y _ o
      rw [←sub_nonneg,r]
      exact intervalIntegral.integral_nonneg o fun _ _ => i _
    intro a _ y _ o h
    have d := u a y o h
    rw [←d.integral_deriv_eq_sub,r]
    refine (intervalIntegral.abs_integral_le_integral_abs o).trans
      (int_le_ae o d.intervalIntegrable_deriv.abs (b' a y) ?_)
    filter_upwards [v a y o,ae_restrict_mem measurableSet_Ioc] with x q m
    exact q (h x (Ioc_subset_Icc_self m))
  have w : AbsolutelyContinuousOnInterval (prim V) 0 1 :=
    (b' 0 1).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
  intro ε e
  obtain ⟨δ,q,d⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp w _ e
  refine ⟨δ,q,fun E y h => lt_of_le_of_lt (Finset.sum_le_sum ?_) (d E y h)⟩
  intro k hv
  obtain ⟨j₁,j₂⟩ := y.1 k hv
  rw [uIcc_of_le zero_le_one] at j₁ j₂
  exact l.dist j₁ j₂
end Cap

end

/-! ## A bounded primitive for collapsing chords -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

def arm (m r u : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f x-u)/(m*r)
def lever (m r u : ℝ) (f P₁ P₂ : ℝ → ℝ) (x : ℝ) :=
  Planar.rad P₁ P₂ x*P₁ x*Real.arctan (arm m r u f x)
def loadAt (m r u : ℝ) (f P₁ P₂ : ℝ → ℝ) (x : ℝ) :=
  (P₁ x)^2/Planar.rad P₁ P₂ x/(1+arm m r u f x^2)

omit w₀ in
theorem atan_le (t) : |Real.arctan t|≤2 :=
  abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan t,Real.pi_lt_four],
    by linarith [Real.arctan_lt_pi_div_two t,Real.pi_lt_four]⟩

omit w₀ in
theorem lever_bound (m r u f P₁ P₂ x) :
    |lever m r u f P₁ P₂ x|≤Planar.rad P₁ P₂ x^2*2 := by
  rw [lever,abs_mul,abs_mul,abs_of_nonneg (rad_nn ..),sq (Planar.rad P₁ P₂ x)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (coord ..) (rad_nn ..))
    (atan_le _) (abs_nonneg _) (mul_self_nonneg _)

omit w₀ in
theorem lever_zero (m r u f) (i : N (P₁ x) (P₂ x)≤0) : lever m r u f P₁ P₂ x=0 := by
  have j : Planar.rad P₁ P₂ x=0 := Real.sqrt_eq_zero_of_nonpos i
  rw [lever,j,zero_mul,zero_mul]

theorem lever_ct (r u) : Continuous (lever m r u f P₁ P₂) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases i : 0<N (P₁ x) (P₂ x)
  · exact (w₀.radius_ct.continuousAt.mul w₀.cx.continuousAt).mul
      (Real.continuous_arctan.continuousAt.comp
        (((w₀.dx _ i).continuousAt.sub continuousAt_const).div_const _))
  have j : Planar.rad P₁ P₂ x=0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt i)
  rw [ContinuousAt,lever_zero m r u f (le_of_not_gt i),tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) (lever_bound m r u f P₁ P₂)
  simpa only [j,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] using
    ((w₀.radius_ct.continuousAt (x:=x)).tendsto.pow 2).mul_const 2

theorem c_one :
    ContDiffOn ℝ 1 f {x | 0<N (P₁ x) (P₂ x)} := by
  have j : Continuous (fun x => N (P₁ x) (P₂ x)) := (w₀.cx.pow 2).add (w₀.cy.pow 2)
  have u : IsOpen {x | 0<N (P₁ x) (P₂ x)} := isOpen_lt continuous_const j
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n:=0) u).mpr
  refine ⟨fun x i => (w₀.dx x i).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply contDiffOn_zero.mpr
  exact (continuousOn_const.mul (w₀.cx.continuousOn.div j.continuousOn
    (fun _ i => ne_of_gt i))).congr (fun x i => (w₀.dx x i).deriv)

theorem lever_interval (r u) (o : a≤b) (h : ∀ x∈Icc a b,0<N (P₁ x) (P₂ x)) :
    AbsolutelyContinuousOnInterval (lever m r u f P₁ P₂) a b := by
  have t := w₀.c_one.mono (show uIcc a b ⊆ {x | 0<N (P₁ x) (P₂ x)} by
    rw [uIcc_of_le o];exact fun x i => h x i)
  have j : ContDiffOn ℝ 1 (fun x => Real.arctan (arm m r u f x)) (uIcc a b) :=
    Real.contDiff_arctan.comp_contDiffOn ((t.sub contDiffOn_const).div_const _)
  exact ((w₀.rad_ac a b).mul (w₀.left_ac a b)).mul j.absolutelyContinuousOnInterval

end Fiber
end Cap

end

/-! ## Pointwise derivative and error of the return primitive -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

def driftNorm (P₁ P₂ : ℝ → ℝ) (x : ℝ) := |deriv P₁ x|+|deriv P₂ x|

omit w₀ in
theorem drift_nn (P₁ P₂ x) : 0≤driftNorm P₁ P₂ x := by unfold driftNorm;positivity

omit w₀ in
theorem load_range (m r u f P₁ P₂ x) :
    loadAt m r u f P₁ P₂ x ∈ Icc 0 (Planar.rad P₁ P₂ x) := by
  have h := rad_nn P₁ P₂ x
  change 0≤loadAt m r u f P₁ P₂ x ∧ _
  unfold loadAt
  refine ⟨by positivity,?_⟩
  apply le_trans (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  calc
    _ ≤ Planar.rad P₁ P₂ x^2/Planar.rad P₁ P₂ x :=
      div_le_div_of_nonneg_right (by rw [rad_sq,N];exact le_add_of_nonneg_right (sq_nonneg _)) h
    _ = _ := by
      rcases h.eq_or_lt with t|t
      · simp [←t]
      rw [pow_two,mul_div_cancel_right₀ _ t.ne']

theorem lever_diff (i : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) (u r : ℝ) :
    |deriv (lever m r u f P₁ P₂) x-loadAt m r u f P₁ P₂ x/r|≤
      4*Planar.rad P₁ P₂ x*driftNorm P₁ P₂ x := by
  obtain ⟨t,v⟩ := rad_d i p q
  have h : HasDerivAt (fun y => Real.arctan (arm m r u f y))
      (1/(1+arm m r u f x^2)*(m*invX (P₁ x) (P₂ x)/(m*r))) x :=
    (((w₀.dx x i).sub_const u).div_const (m*r)).arctan
  have y := (t.hasDerivAt.mul p.hasDerivAt).mul h
  change |deriv ((Planar.rad P₁ P₂*P₁)*(fun y => Real.arctan (arm m r u f y))) x-loadAt m r u f P₁ P₂ x/r|≤_
  have j : Planar.rad P₁ P₂ x*P₁ x*(1/(1+arm m r u f x^2)*(m*invX (P₁ x) (P₂ x)/(m*r)))=
      loadAt m r u f P₁ P₂ x/r := by
    have d := rad_pos i
    have l := w₀.mass
    rw [loadAt,invX,←rad_sq]
    by_cases e : r=0
    · simp [e]
    field_simp
  rw [y.deriv,Pi.mul_apply,j,add_sub_cancel_right,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (atan_le _) (abs_nonneg _))
  have n := rad_nn P₁ P₂ x
  have g₁ : |deriv (Planar.rad P₁ P₂) x*P₁ x|≤driftNorm P₁ P₂ x*Planar.rad P₁ P₂ x := by
    rw [abs_mul]
    exact mul_le_mul v (coord ..) (abs_nonneg _) (drift_nn ..)
  have g₂ : |Planar.rad P₁ P₂ x*deriv P₁ x|≤Planar.rad P₁ P₂ x*driftNorm P₁ P₂ x := by
    rw [abs_mul,abs_of_nonneg n]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) n
  linarith only [(abs_add_le _ _).trans (add_le_add g₁ g₂)]

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.extend_ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.lever_interval
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.lever_diff
