import LengthGrowth.TwoEnds.ControlWeights

/-! # Uniform difference estimates for the two basic inputs -/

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

theorem low (a : Profile) (η : ℝ) (c : 1 ≤ C) (i : Fin 2) :
    Control small (fun (S : Strip a η C) x => S.P.low x i) := by
  have u := zero_lt_one.trans_le c
  refine ⟨fun S x _ => S.P.low_joint x i,2*C,by positivity,fun S x y hx hy t ht s hs => ?_⟩
  have e (x : Sources) (j : S.In x) : |S.P.low x i t s| ≤ 2*C*small S t := by
    apply (S.P.low_le S.initial S.speed.le x i ht hs).trans
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (show ‖x‖ ≤ radius S.R from j)
        (by positivity : 0 ≤ C * sqrt S.R)) (by norm_num : (0:ℝ) ≤ 2))
          (exp_pos _).le).trans_eq ?_
    rw [small,sizeAt]
    ring
  refine ⟨e x hx,e y hy,(S.P.low_diff S.initial S.speed.le x y i ht hs).trans_eq ?_⟩
  rw [small,show 2*C*(sizeAt S.R*exp (-η*t))*S.ratio x y =
    2*C*exp (-η*t)*(sizeAt S.R*S.ratio x y) by ring,S.scale]
  ring

theorem move (a : Profile) (k : 0 < η) (c : 1 ≤ C) :
    Control amp (fun (S : Strip a η C) x t _ => S.P.move x t) := by
  have u := zero_lt_one.trans_le c
  refine ⟨fun S x _ => (S.P.move_cont k x).comp continuous_fst,
    (sqrt η)⁻¹*C,by positivity,fun S x y hx hy t _ _ _ => ?_⟩
  have e (x : Sources) (j : S.In x) : |S.P.move x t| ≤ (sqrt η)⁻¹*C*amp S t := by
    apply (S.P.move_le k x t).trans
    rw [amp,sizeAt,mul_assoc _ C (sqrt S.R * radius S.R),← mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show ‖x‖ ≤ radius S.R from j) (by positivity : 0 ≤ C*sqrt S.R)) (by positivity)
  refine ⟨e x hx,e y hy,(S.P.move_diff k x y t).trans_eq ?_⟩
  rw [amp,mul_assoc _ (sizeAt S.R),S.scale]
  ring

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.low
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.move
