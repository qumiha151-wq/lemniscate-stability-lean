import LengthGrowth.TwoEnds.SpeedLift

/-! # The Lipschitz constant for the full weighted speed correction goes to zero -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Chart
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

variable (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C)

include h k c

omit h k c in
theorem ceiling_ratio (S : Strip a η C) (x y : Sources) :
    ceiling S.R * S.ratio x y = S.R^2 * radius S.R * ‖x-y‖ := by
  rw [ceiling,sizeAt,mul_pow,Real.sq_sqrt S.pos.le,Strip.ratio]
  have v := radius_pos S.R
  field_simp

theorem speed_lipschitz :
    ∃ B : ℝ, 0 < B ∧ ∀ (S : Strip a η C) x y, S.In x → S.In y →
      ‖S.P.liftRate x - S.P.liftRate y‖ ≤ B * S.R^2 * radius S.R * ‖x-y‖ := by
  obtain ⟨A,b,q⟩ := speed_estimate h k c
  refine ⟨A*(sqrt (η/2))⁻¹,by positivity,fun S x y hx hy => ?_⟩
  have v : ∀ᵐ t ∂half, |(S.P.liftRate x - S.P.liftRate y) t| ≤
      (A * (ceiling S.R * S.ratio x y)) * fade (η/2) t := by
    filter_upwards [S.lift hx,S.lift hy,Lp.coeFn_sub (S.P.liftRate x) (S.P.liftRate y),half_pos]
      with t u v w ht
    rw [w,Pi.sub_apply,u,v]
    exact (q S x y hx hy t ht.le).diff.trans_eq (by ring)
  exact (fade_norm (by positivity : 0 < η/2) v).trans_eq (by rw [ceiling_ratio]; ring)

theorem speed_small :
    ∀ᶠ R : ℝ in atTop, ∀ S : Strip a η C, S.R = R →
      SmallMap R S.P.liftRate := by
  obtain ⟨B,_,e⟩ := speed_lipschitz h k c
  filter_upwards [absorb_power B 2 (by norm_num : (0:ℝ) < 1/2)] with R v
  rintro S rfl
  refine ⟨by rw [S.lift_zero,norm_zero]; exact div_nonneg (radius_pos _).le (by norm_num),fun x y hx hy => ?_⟩
  exact (e S x y hx hy).trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.ceiling_ratio
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.speed_lipschitz
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.speed_small
