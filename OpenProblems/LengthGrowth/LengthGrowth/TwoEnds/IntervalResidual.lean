import LengthGrowth.TwoEnds.ProfileResidual

/-! # Spatial L² error and endpoint speeds for the reference motion -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

variable {F : (Fin 4 → ℝ) → ℝ}

variable {f g : ℝ → ℝ → ℝ}

theorem sqrt_weight (h : 0 ≤ A) : Real.sqrt A ≤ 256 * boost A := by
  have p : Real.sqrt A ≤ 1+A := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  unfold boost
  linarith [Real.add_one_le_exp ((1/256)*A)]

def squareCost (A : ℝ) (g : ℝ → ℝ) := ∫ x in (0:ℝ)..A, (g x)^2

theorem square_nonneg (h : 0 ≤ A) (r : ℝ → ℝ) : 0 ≤ squareCost A r :=
  intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _)

theorem Small.square (hf : Small f) :
    ∃ C : ℝ, 0 < C ∧ ∀ A, 1 ≤ A → Real.sqrt (squareCost A (f A)) ≤ C * damp A := by
  obtain ⟨D,d,k⟩ := hf
  refine ⟨D*256,by positivity,fun A hA => ?_⟩
  have h := zero_le_one.trans hA
  have p := fast_pos A
  have b : ‖squareCost A (f A)‖ ≤ (D*fast A)^2 * |A-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Icc 0 A := (uIcc_of_le h) ▸ uIoc_subset_uIcc hx
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (k A hA x hx') 2
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg h] at b
  refine (Real.sqrt_le_sqrt ((le_abs_self _).trans b)).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos (by positivity : 0 < D * fast A)]
  refine (mul_le_mul_of_nonneg_left (sqrt_weight h) (by positivity : 0 ≤ D * fast A)).trans ?_
  rw [show D * fast A * (256 * boost A) = D*256 * (boost A * fast A) by ring]
  exact mul_le_mul_of_nonneg_left (boost_fast le_rfl) (by positivity)

def armCost (a : Profile) (A : ℝ) :=
  Real.sqrt (squareCost A (remainder a A)) + |speedError a A|

theorem arm_cost (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ A, 1 ≤ A → armCost a A ≤ C * damp A := by
  obtain ⟨B,b,n⟩ := (remainder_small h).square
  obtain ⟨D,d,k⟩ := speed_small h
  refine ⟨B+D,by positivity,fun A hA => ?_⟩
  rw [armCost,add_mul]
  exact add_le_add (n A hA) ((k A hA).trans
    (mul_le_mul_of_nonneg_left (fast_le (zero_le_one.trans hA)) d.le))

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.Small.square
#print axioms LengthGrowth.TwoEnds.Cut.arm_cost
