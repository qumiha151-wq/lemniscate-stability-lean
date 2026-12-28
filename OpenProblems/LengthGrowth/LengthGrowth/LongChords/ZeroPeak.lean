import LengthGrowth.LongChords.ZeroLoad

/-! # The local stress alternative -/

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

theorem increment_sq (o : a≤b) (d : AbsolutelyContinuousOnInterval f a b)
    (j : 0≤A) (k : IntervalIntegrable g volume a b)
    (l : ∀ᵐ x ∂volume.restrict (Ioc a b), A*deriv f x^2≤g x) :
    A*(f b-f a)^2≤(b-a)*(∫ x in a..b,g x) := by
  rcases o.eq_or_lt with i|i
  · simp [i]
  let P := f b-f a
  let Q := b-a
  have u := d.intervalIntegrable_deriv.const_mul (2*A*Q*P)
  have v := k.const_mul (Q^2)
  have h := int_le_ae o (u.sub (intervalIntegrable_const (c:=A*P^2))) v
  have e : (∫ x in a..b,2*A*Q*P*deriv f x-A*P^2)≤∫ x in a..b,Q^2*g x := by
    apply h
    filter_upwards [l] with x t
    linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg Q),
      mul_nonneg j (sq_nonneg (Q*deriv f x-P))]
  rw [intervalIntegral.integral_sub u intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul,d.integral_deriv_eq_sub,
    intervalIntegral.integral_const_mul] at e
  apply le_of_mul_le_mul_left _ (sub_pos.mpr i)
  unfold P Q at e
  linarith only [e]

theorem oscillation_sq (o : b-a≤8*r) (d : ∀ x y,AbsolutelyContinuousOnInterval f x y)
    (j : 0≤A) (k : IntervalIntegrable g volume a b) (v : ∀ x,0≤g x)
    (l : ∀ᵐ x ∂volume.restrict (Ioc a b), A*deriv f x^2≤g x)
    (s : x∈Icc a b) (t : y∈Icc a b) :
    A*(f x-f y)^2≤8*r*(∫ z in a..b,g z) := by
  have h {x y} (w : x≤y) (i : x∈Icc a b) (u : y∈Icc a b) :
      A*(f y-f x)^2≤8*r*(∫ z in a..b,g z) := by
    have b₁ : IntervalIntegrable g volume x y :=
      k.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc i) (Icc_subset_uIcc u))
    have q := increment_sq w (d x y) j b₁ (ae_mono (Measure.restrict_mono
      (Ioc_subset_Ioc i.1 u.2) (le_refl volume)) l)
    have z := intervalIntegral.integral_mono_interval i.1 w u.2 (Eventually.of_forall v) k
    exact q.trans (mul_le_mul (by linarith [i.1,u.2]) z
      (intervalIntegral.integral_nonneg w fun _ _ => v _) (by linarith [i.1,u.2]))
  rcases le_total y x with i|i
  · exact h i t s
  rw [sub_sq_comm]
  exact h i s t
end Cap

end

/-! ## The fifth-power alternative for the stress amplitude -/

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

omit w₀ in
theorem fourth (P₁ P₂ x) : amplitude P₁ P₂ x^4=N (P₁ x) (P₂ x) := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,amp_sq,rad_sq]

def magnitude (P₁ P₂ : ℝ → ℝ) (x : ℝ) := N (P₁ x) (P₂ x)

theorem mag_ac (a b) : AbsolutelyContinuousOnInterval (magnitude P₁ P₂) a b := by
  have h := w₀.left_ac a b
  have v := w₀.right_ac a b
  rw [show magnitude P₁ P₂=P₁*P₁+P₂*P₂ by ext x;simp only [magnitude,N,pow_two,Pi.mul_apply,Pi.add_apply]]
  exact (h.mul h).add (v.mul v)

omit w₀ in
theorem mag_bound (p : DifferentiableAt ℝ P₁ x) (q : DifferentiableAt ℝ P₂ x)
    (i : amplitude P₁ P₂ x≤A) :
    deriv (magnitude P₁ P₂) x^2≤4*A^3*smallDensity P₁ P₂ x := by
  have h : deriv (magnitude P₁ P₂) x=2*P₁ x*deriv P₁ x+2*P₂ x*deriv P₂ x := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using!
      ((p.hasDerivAt.pow 2).add (q.hasDerivAt.pow 2)).deriv
  rw [h]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (amp_nn ..) i 3) (by norm_num : (0:ℝ)≤4)) (small_nn ..))
  rw [smallDensity,←mul_assoc,mul_assoc (4:ℝ),←pow_succ,fourth]
  unfold gradient N
  linarith only [sq_nonneg (P₁ x*deriv P₂ x-P₂ x*deriv P₁ x)]

theorem mag_gap (o : b-a≤8*r) (i : ∀ x∈Icc a b,amplitude P₁ P₂ x≤A)
    (s : x∈Icc a b) (t : y∈Icc a b) :
    (amplitude P₁ P₂ x^4-amplitude P₁ P₂ y^4)^2≤
      32*r*A^3*(∫ z in a..b,smallDensity P₁ P₂ z) := by
  have n := (amp_nn ..).trans (i x s)
  have j := oscillation_sq o w₀.mag_ac (A:=1) zero_le_one
    ((w₀.amount a b).const_mul (4*A^3))
    (fun z => mul_nonneg (by positivity) (small_nn ..)) (x:=x) (y:=y)
  have q : ∀ᵐ z ∂volume.restrict (Ioc a b),1*deriv (magnitude P₁ P₂) z^2≤
      4*A^3*smallDensity P₁ P₂ z := by
    filter_upwards [w₀.smooth_ae (s.1.trans s.2),ae_restrict_mem measurableSet_Ioc] with z u v
    rw [one_mul];exact mag_bound u.1 u.2.1 (i z (Ioc_subset_Icc_self v))
  have l := j q s t
  rw [intervalIntegral.integral_const_mul,one_mul,magnitude,magnitude] at l
  rw [fourth,fourth]
  linarith only [l]

end Fiber
end Cap

end

/-! ## High peak forces all stresses into a single cone -/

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

def localD (P₁ P₂ : ℝ → ℝ) (a b : ℝ) := ∫ z in a..b,smallDensity P₁ P₂ z

omit w₀ in
theorem local_nn (P₁ P₂) (o : a≤b) : 0≤localD P₁ P₂ a b :=
  intervalIntegral.integral_nonneg o fun _ _ => small_nn ..

theorem peak (o : a≤b) :
    ∃ A,0≤A ∧ A^2≤M ∧ (∀ x∈Icc a b,amplitude P₁ P₂ x≤A) ∧
      ∃ y∈Icc a b,amplitude P₁ P₂ y=A := by
  obtain ⟨y,u,v⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr o)
    (show ContinuousOn (amplitude P₁ P₂) (Icc a b) from w₀.radius_ct.sqrt.continuousOn)
  exact ⟨_,amp_nn P₁ P₂ y,(amp_sq ..).trans_le (w₀.top y),fun _ j => v j,y,u,rfl⟩

theorem wide (o : b-a≤8*r) (i : ∀ x∈Icc a b,amplitude P₁ P₂ x≤A)
    (t : y∈Icc a b) (v : amplitude P₁ P₂ y=A) (j : 0<r)
    (n : 262144*r*localD P₁ P₂ a b<A^5) :
    ∀ x∈Icc a b,A/2≤amplitude P₁ P₂ x := by
  have h : 0<A := by
    have h₁ := local_nn P₁ P₂ (t.1.trans t.2)
    have h₂ := (amp_nn ..).trans_eq v
    rcases h₂.eq_or_lt with r₀|r₀
    · rw [←r₀] at n
      exact False.elim (n.not_ge (by norm_num;positivity))
    exact r₀
  intro x s
  have u := w₀.mag_gap o i t s
  rw [v] at u
  have p : (A^4-amplitude P₁ P₂ x^4)^2<(A^4/2)^2 := by
    unfold localD at n
    have b₁ := mul_lt_mul_of_pos_left n (pow_pos h 3)
    linarith only [u,b₁,pow_pos h 8]
  by_contra! z
  have q := pow_le_pow_left₀ (amp_nn ..) z.le 4
  have h₁ : A^4/2≤A^4-amplitude P₁ P₂ x^4 := by linarith [pow_nonneg h.le 4]
  exact p.not_ge (pow_le_pow_left₀ (by positivity) h₁ 2)

theorem gap_sq (o : b-a≤8*r) (h : 0<A) (v : ∀ x∈Icc a b,A/2≤amplitude P₁ P₂ x)
    (s : x∈Icc a b) (t : y∈Icc a b) :
    (P₁ x-P₁ y)^2≤16*r*localD P₁ P₂ a b/A := by
  have q : ∀ᵐ z ∂volume.restrict (Ioc a b),A/2*deriv P₁ z^2≤smallDensity P₁ P₂ z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z u
    exact mul_le_mul (v z (Ioc_subset_Icc_self u)) (le_add_of_nonneg_right (sq_nonneg _))
      (sq_nonneg _) (amp_nn ..)
  have l := oscillation_sq o w₀.left_ac (half_pos h).le (w₀.amount a b)
    (small_nn _ _) q s t
  rw [le_div_iff₀ h,localD]; linarith only [l]

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.oscillation_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.mag_gap
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.wide
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.gap_sq
