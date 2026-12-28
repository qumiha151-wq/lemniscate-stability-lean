import PhaseHullFlow.RelativeIntegral

/-! # Physical velocity and the cost of changing the tangent -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
def speed (z : Slice P) := fun x => 1/z.u x^2
def coeff (β : ℝ) (z : Slice P) := fun x => 3*β*z.u x^8
def ux (z : Slice P) := z.tangent z.x
def uy (z : Slice P) := z.tangent z.y
def spend (z : Slice P) := fun x => deriv (ux z) x^2+deriv (uy z) x^2

theorem speed_pos (z : Slice P) (x : ℝ) : 0<speed z x :=
  one_div_pos.mpr (sq_pos_of_pos (z.positive _))

theorem speed_ac (z : Slice P) : AbsolutelyContinuousOnInterval (speed z) 0 P := by
  exact tangent_ac z (f:=fun _ => 1) ⟨ac_const _ _ _,by simp [deriv_const]⟩

theorem speed_diff (u : DifferentiableAt ℝ z.u x) :
    HasDerivAt (speed z) (-2*deriv z.u x/z.u x^3) x := by
  have r := z.positive x
  refine ((hasDerivAt_const x (1:ℝ)).fun_div (u.hasDerivAt.fun_pow 2)
    (sq_pos_of_pos r).ne').congr_deriv ?_
  push_cast
  field_simp
  ring

theorem tangent_val (z : Slice P) (f : ℝ → ℝ) (x : ℝ) :
    z.tangent f x = speed z x*f x := by unfold Slice.tangent speed;ring

theorem velocity_eq (i : DifferentiableAt ℝ z.u x) (f : ℝ → ℝ) (β : ℝ) :
    z.velocity β f x = -coeff β z x*(speed z x*deriv f x-deriv (speed z) x*f x) := by
  rw [(speed_diff i).deriv]
  have r := z.positive x
  unfold coeff speed Slice.velocity
  field_simp
  ring
end Relative
end Angular

end

/-! ## Pointwise derivatives on a regular slice -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
structure Point (z : Slice P) (x : ℝ) : Prop where
  du : DifferentiableAt ℝ z.u x
  dx : DifferentiableAt ℝ z.x x
  dy : DifferentiableAt ℝ z.y x

theorem points (z : Slice P) : ∀ᵐ x,x∈uIoc 0 P → Point z x := by
  filter_upwards [z.au.1.ae_differentiableAt,z.ax.1.ae_differentiableAt,
    z.ay.1.ae_differentiableAt] with x i j k a
  have w := uIoc_subset_uIcc a
  exact ⟨i w,j w,k w⟩

theorem Point.sp (h : Point z x) : HasDerivAt (speed z) (deriv (speed z) x) x :=
  (speed_diff h.du).differentiableAt.hasDerivAt

theorem Point.fx (h : Point z x) :
    HasDerivAt z.x (-z.y x*crosses z x) x :=
  h.dx.hasDerivAt.congr_deriv (cross_value z h.dx h.dy).1

theorem Point.fy (h : Point z x) :
    HasDerivAt z.y (z.x x*crosses z x) x :=
  h.dy.hasDerivAt.congr_deriv (cross_value z h.dx h.dy).2.1

theorem Point.energy (h : Point z x) :
    spend z x=fuel (speed z x) (deriv (speed z) x) (crosses z x) := by
  have a : ux z=fun t => speed z t*z.x t := funext (tangent_val _ _)
  have b : uy z=fun t => speed z t*z.y t := funext (tangent_val _ _)
  rw [spend,a,b,(h.sp.fun_mul h.fx).deriv,(h.sp.fun_mul h.fy).deriv]
  unfold fuel
  linear_combination (deriv (speed z) x^2+(speed z x*crosses z x)^2)*z.unit x
end Relative
end Angular

end

/-! ## Derivative estimate for the tangent components -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
theorem tested_unit (h : Tested P d (fun t => -2*f t))
    (i : AbsolutelyContinuousOnInterval f 0 P) (j : 0≤d) :
    Tested P d f := by
  have u := h.1.2
  have m : IntervalIntegrable (fun t => (1/4)*(deriv (fun y => -2*f y) t)^2) volume 0 P :=
    u.const_mul _
  have w : ∀ᵐ t,t∈uIoc 0 P → (1/4)*(deriv (fun y => -2*f y) t)^2=deriv f t^2 := by
    filter_upwards [i.ae_differentiableAt] with t a k
    rw [((a (uIoc_subset_uIcc k)).hasDerivAt.const_mul (-2)).deriv]
    ring
  refine ⟨⟨i.intervalIntegrable_deriv,m.congr_ae ?_⟩,?_⟩
  · filter_upwards [ae_restrict_of_ae w,ae_restrict_mem measurableSet_uIoc] with x l k
    exact l k
  rw [normSq,←intervalIntegral.integral_congr_ae w,intervalIntegral.integral_const_mul]
  have r := h.2
  unfold normSq at r
  linarith only [r,j]
end Relative
end Angular

end

/-! ## Regularity data in the comparison estimate -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
structure Size (z : Slice P) (d : ℝ) : Prop where
  one : 1≤d
  dx : Tested P d (ux z)
  dy : Tested P d (uy z)

structure Band (z : Slice P) (β α Λ R : ℝ) : Prop where
  medium : Medium P α Λ (coeff β z)
  one : 1≤R
  high : Λ≤R
  low : ∀ x∈Icc (0:ℝ) P,1≤R*speed z x
  top : ∀ x∈Icc (0:ℝ) P,Λ*speed z x≤R
  ceiling : ∀ x∈Icc (0:ℝ) P,speed z x≤R

variable {Z : ℝ → Slice P}

theorem size_at (s : Regular a b G D Z X Y) (w : Clock a b G D N) (i : t∈G) :
    Size (Z t) (D t) :=
  ⟨w.pos _,tested_unit (s.dx t i) (tangent_ac _ (Z t).ax) (zero_le_one.trans (w.pos _)),
    tested_unit (s.dy t i) (tangent_ac _ (Z t).ay) (zero_le_one.trans (w.pos _))⟩

theorem Size.int (h : Size z d) : IntervalIntegrable (spend z) volume 0 P :=
  h.dx.1.2.add h.dy.1.2

theorem Size.bound (h : Size z d) : (∫ x in 0..P,spend z x) ≤ 2*d := by
  unfold spend
  rw [intervalIntegral.integral_add h.dx.1.2 h.dy.1.2,two_mul]
  exact add_le_add h.dx.2 h.dy.2

theorem size_dominate (h : Size z d) (u : AbsolutelyContinuousOnInterval f 0 P)
    (k : ∀ᵐ x,x∈uIoc 0 P → deriv f x^2 ≤ K*spend z x) (w : 0≤K) :
    Tested P (K*(2*d)) f := by
  have y := h.int.const_mul K
  have l : ∀ᵐ x ∂volume.restrict (uIoc 0 P),deriv f x^2≤K*spend z x := by
    filter_upwards [ae_restrict_of_ae k,ae_restrict_mem measurableSet_uIoc] with x i j
    exact i j
  have r : IntervalIntegrable (fun x => deriv f x^2) volume 0 P := by
    apply y.mono_fun' (u.intervalIntegrable_deriv.def'.aestronglyMeasurable.pow 2)
    filter_upwards [l] with x i
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact i
  refine ⟨⟨u.intervalIntegrable_deriv,r⟩,le_trans ?_ (mul_le_mul_of_nonneg_left h.bound w)⟩
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_ae_restrict z.period.le r y
  rwa [←Measure.restrict_congr_set Ioc_ae_eq_Icc,←uIoc_of_le z.period.le]
end Relative
end Angular

end

/-! ## Control of radial and angular derivatives by the actual tangent -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
theorem Size.rad (h : Size z d) : Tested P (2*d) (speed z) := by
  rw [←one_mul (2*d)]
  apply size_dominate h (speed_ac z) _ zero_le_one
  filter_upwards [points z] with x i j
  rw [(i j).energy,one_mul,fuel]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem Band.pos (w : Band z β α Λ R) : 0<R := zero_lt_one.trans_le w.one

theorem Band.angular (w : Band z β α Λ R) (i : Point z x) (j : x∈Icc 0 P) :
    z.angleD x ≤ R^2*spend z x := by
  rw [←(cross_value z i.dx i.dy).2.2,i.energy,fuel]
  have t := pow_le_pow_left₀ zero_le_one (w.low _ j) 2
  linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg (crosses z x)),
    sq_nonneg (R*deriv (speed z) x)]

theorem Band.turn (w : Band z β α Λ R) (h : Size z d) :
    Radius.turn z≤R^2*(2*d) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.bound (sq_nonneg R))
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_ae_restrict z.period.le z.angle_fin (h.int.const_mul _)
  rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [ae_restrict_of_ae (points z),ae_restrict_mem measurableSet_Ioc] with x i j
  exact w.angular (i (by rwa [uIoc_of_le z.period.le])) (Ioc_subset_Icc_self j)

theorem Band.elliptic (w : Band z β α Λ R) (i : x∈Icc 0 P) (j : b∈Icc α Λ) :
    0<b ∧ α/R≤b*speed z x ∧ b*speed z x≤R ∧ b≤R := by
  refine ⟨w.medium.pos.trans_le j.1,(div_le_iff₀ w.pos).mpr ?_,
    (mul_le_mul_of_nonneg_right j.2 (speed_pos z _).le).trans (w.top x i),j.2.trans w.high⟩
  linarith only [j.1,mul_le_mul_of_nonneg_left (w.low x i) (w.medium.pos.trans_le j.1).le]
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.speed_diff
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.velocity_eq
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Point.energy
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.tested_unit
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.size_at
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Size.bound
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Size.rad
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Band.turn
