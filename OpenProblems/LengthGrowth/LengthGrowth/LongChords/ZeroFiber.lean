import LengthGrowth.LongChords.ZeroDyadic

/-! # Periodic stresses on active slices -/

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

theorem loop_int (p : Periodic f) (i : Integrable f sliceVol) (a b) :
    IntervalIntegrable f volume a b :=
  p.intervalIntegrable one_ne_zero (t:=0) (by
    rw [zero_add]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr i) _ _

theorem loop_ac (p : Periodic f) (i : AbsolutelyContinuousOnInterval f 0 1) (a b) :
    AbsolutelyContinuousOnInterval f a b := by
  have v := Balance.deriv_loop p
  have g := loop_int v i.intervalIntegrable_deriv.1
  have u : Periodic (prim (deriv f)) := by
    intro x
    rw [prim,prim,←intervalIntegral.integral_add_adjacent_intervals (g 0 x) (g x (x+1)),
      v.intervalIntegral_add_eq x 0,zero_add,i.integral_deriv_eq_sub,
      (show f 1=f 0 by simpa using p 0),sub_self,add_zero]
  have w (x) : prim (deriv f) x=f x-f 0 := by
    have y {g} (l : Periodic g) : g (Int.fract x)=g x := by
      simpa only [Int.fract,zsmul_eq_mul,mul_one] using l.sub_zsmul_eq (x:=x) ⌊x⌋
    rw [←y u,←y p]
    exact (i.mono (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Balance.rem_mem x)))).integral_deriv_eq_sub
  have j : f=(fun x => (∫ t in a..x,deriv f t)+f a) := by
    ext x
    rw [←intervalIntegral.integral_interval_sub_left (g 0 x) (g 0 a)]
    change f x=prim (deriv f) x-prim (deriv f) a+f a
    rw [w,w]; ring
  have k := (g a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  exact j.symm ▸ (show AbsolutelyContinuousOnInterval (fun x => (∫ t in a..x,deriv f t)+f a) a b from
    k.add (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval)

structure Fiber (m M : ℝ) (f g P₁ P₂ : ℝ → ℝ) : Prop extends Regular m f g P₁ P₂ where
  mf : Measurable f
  mg : Measurable g
  pf : Periodic f
  pg : Periodic g
  ax : AbsolutelyContinuousOnInterval P₁ 0 1
  ay : AbsolutelyContinuousOnInterval P₂ 0 1
  top : ∀ x,rad P₁ P₂ x≤M
  finite : Integrable (smallDensity P₁ P₂) sliceVol

theorem to_fiber (v : Visit z₁ τ μ Y₁ Y₂ σ s D)
    (i : Integrable (work μ Y₁ Y₂ s) sliceVol) :
    Fiber (μ s) M (canon Y₁ s) (canon Y₂ s) (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) :=
  let u := v.limit.fst.canon.bv _ v.mem
  let w := v.limit.snd.canon.bv _ v.mem
  ⟨v.regular,u.measurable,w.measurable,u.periodic,w.periodic,v.ac.1,v.ac.2,rad_cap v,i⟩
end Cap

end

/-! ## Stress amplitudes and periodic local energy -/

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

theorem flipN (x y) : N x y=N y x := add_comm _ _
theorem flipRad (f g) : Planar.rad f g=Planar.rad g f := by
  ext x; change √(N (f x) (g x))=√(N (g x) (f x)); rw [flipN]
theorem flipAmp (f g) : amplitude f g=amplitude g f := by
  ext x; rw [amplitude,amplitude,flipRad]
theorem flipSmall (f g) : smallDensity f g=smallDensity g f := by
  ext x; rw [smallDensity,smallDensity,flipAmp,gradient,gradient,flipN]

theorem rad_nn (f g x) : 0≤Planar.rad f g x := Real.sqrt_nonneg _
theorem rad_sq (f g x) : Planar.rad f g x^2=N (f x) (g x) := Real.sq_sqrt (Planar.pos ..)
theorem amp_nn (f g x) : 0≤amplitude f g x := Real.sqrt_nonneg _
theorem amp_sq (f g x) : amplitude f g x^2=Planar.rad f g x := Real.sq_sqrt (rad_nn ..)
theorem rad_pos (i : 0<N (f x) (g x)) : 0<Planar.rad f g x := Real.sqrt_pos.mpr i
theorem coord (f g x) : |f x|≤Planar.rad f g x :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
theorem coord' (f g x) : |g x|≤Planar.rad f g x := by rw [flipRad];exact coord ..

theorem radius_add (f g x y) : Planar.rad f g x≤Planar.rad f g y+(|f x-f y|+|g x-g y|) := by
  have j (x y r : ℝ) (i : |y|≤r) :
      x^2≤y^2+2*r*|x-y|+|x-y|^2 := by
    have h : y*(x-y)≤r*|x-y| :=
      (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right i (abs_nonneg _))
    nlinarith only [h,sq_abs (x-y)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (rad_nn ..) (by positivity),?_⟩
  have a := rad_sq f g y
  unfold N at *
  nlinarith only [a,j (f x) _ _ (coord f g y),j (g x) _ _ (coord' f g y),
    mul_nonneg (abs_nonneg (f x-f y)) (abs_nonneg (g x-g y))]

theorem rad_change (f g x y) : |Planar.rad f g x-Planar.rad f g y|≤|f x-f y|+|g x-g y| := by
  have t := radius_add f g y x
  rw [abs_sub_comm (f y),abs_sub_comm (g y)] at t
  exact abs_sub_le_iff.mpr ⟨by linarith only [radius_add f g x y],by linarith only [t]⟩

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

theorem flip : Fiber m M g f P₂ P₁ := by
  refine ⟨⟨w₀.mass,w₀.cy,w₀.cx,w₀.py,w₀.px,?_,?_,?_⟩,w₀.mg,w₀.mf,w₀.pg,w₀.pf,w₀.ay,w₀.ax,?_,?_⟩
  · exact w₀.nz.mono fun x j => by rwa [flipN]
  · intro x j; rw [flipN] at j
    rw [invX,flipN]; exact w₀.dy _ j
  · intro x j; rw [flipN] at j
    rw [invY,flipN]; exact w₀.dx _ j
  · rw [flipRad]; exact w₀.top
  rw [flipSmall]; exact w₀.finite

theorem per : Periodic (smallDensity P₁ P₂) := by
  intro x
  simp only [smallDensity,amplitude,Planar.rad,gradient,w₀.px x,w₀.py x,
    Balance.deriv_loop w₀.px x,Balance.deriv_loop w₀.py x]

theorem amount (a b) : IntervalIntegrable (smallDensity P₁ P₂) volume a b :=
  loop_int w₀.per w₀.finite _ _

end Fiber
end Cap

end

/-! ## Absolute continuity and derivative bounds on the circle -/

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

theorem left_ac (a b) : AbsolutelyContinuousOnInterval P₁ a b := loop_ac w₀.px w₀.ax _ _
theorem right_ac (a b) : AbsolutelyContinuousOnInterval P₂ a b := loop_ac w₀.py w₀.ay _ _

theorem rad_ac (a b) : AbsolutelyContinuousOnInterval (Planar.rad P₁ P₂) a b := by
  apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
  intro ε i
  obtain ⟨u,r,q⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp (w₀.left_ac a b) _ (half_pos i)
  obtain ⟨v,t,y⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp (w₀.right_ac a b) _ (half_pos i)
  refine ⟨min u v,lt_min r t,fun E w h => ?_⟩
  have h₁ := q E w (lt_min_iff.mp h).1
  have h₂ := y E w (lt_min_iff.mp h).2
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun j _ =>
    show dist (Planar.rad P₁ P₂ (E.2 j).1) (Planar.rad P₁ P₂ (E.2 j).2)≤
      dist (P₁ (E.2 j).1) (P₁ (E.2 j).2)+dist (P₂ (E.2 j).1) (P₂ (E.2 j).2) from
        rad_change P₁ P₂ _ _)) ?_
  rw [Finset.sum_add_distrib]
  linarith only [h₁,h₂]

theorem smooth_ae (o : a≤b) :
    ∀ᵐ x ∂volume.restrict (Ioc a b),DifferentiableAt ℝ P₁ x ∧ DifferentiableAt ℝ P₂ x ∧
      0<N (P₁ x) (P₂ x) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
    (w₀.left_ac a b).ae_differentiableAt,ae_restrict_of_ae (w₀.right_ac a b).ae_differentiableAt,
    ae_restrict_of_ae (positive_line w₀.toRegular)] with x i j k l
  have y : x∈uIcc a b := by rw [uIcc_of_le o];exact Ioc_subset_Icc_self i
  exact ⟨j y,k y,l⟩

omit w₀ in
theorem rad_d (i : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) :
    DifferentiableAt ℝ (Planar.rad P₁ P₂) x ∧
    |deriv (Planar.rad P₁ P₂) x|≤|deriv P₁ x|+|deriv P₂ x| := by
  have d := ((p.hasDerivAt.pow 2).add (q.hasDerivAt.pow 2)).sqrt i.ne'
  refine ⟨d.differentiableAt,?_⟩
  have h : deriv (Planar.rad P₁ P₂) x=(2*P₁ x*deriv P₁ x+2*P₂ x*deriv P₂ x)/(2*Planar.rad P₁ P₂ x) := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using! d.deriv
  rw [h,abs_div,abs_of_pos (mul_pos (by norm_num) (rad_pos i)),div_le_iff₀
    (mul_pos (by norm_num) (rad_pos i)),add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),mul_comm (|deriv P₁ x|)]
    gcongr
    exact coord ..
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),mul_comm (|deriv P₂ x|)]
  gcongr
  exact coord' ..

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.to_fiber
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.flip
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.amount
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.rad_ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.rad_d
