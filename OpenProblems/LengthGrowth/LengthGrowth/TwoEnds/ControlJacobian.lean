import LengthGrowth.TwoEnds.ControlInputs

/-! # Uniform control of the coordinate Jacobian, inverse and their small parts -/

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

theorem jet (a : Profile) (η C : ℝ) {i : ℕ} (e : i ≤ 4) :
    Control one (fun (S : Strip a η C) _ t s => iteratedDeriv i (cutoff (S.len t)) s) := by
  have h := bound_nonneg
  refine Control.independent _ (fun S => cutoff_deriv_cont S.len_cont S.length i)
    (show 0 < Join.bound+1 by linarith) ?_
  intro S t _ s _
  exact (cutoff_bound (S.length t) s e).trans ((div_le_self h
    (one_le_pow₀ (S.length t))).trans (by linarith))

theorem tail (a : Profile) (η C : ℝ) :
    Control one (fun (S : Strip a η C) _ t s => Chart.tail (S.len t) s) := by
  refine Control.independent _ (fun S =>
    continuous_const.sub (cutoff_cont S.len_cont S.length)) zero_lt_one ?_
  intro S t _ s _
  rw [Chart.tail,abs_of_nonneg (sub_nonneg.mpr (cutoff_le_one _ _))]
  exact sub_le_self _ (cutoff_nonneg _ _)

theorem cutTime (a : Profile) (η C : ℝ) :
    Control one (fun (S : Strip a η C) _ t s => Join.rate (S.len t) a.w s) := by
  have h := mul_nonneg (abs_nonneg a.w) bound_nonneg
  refine Control.independent _ (fun S => rate_cont S.len_cont S.length a.w)
    (show 0 < |a.w| * Join.bound+1 by linarith) ?_
  intro S t _ s _
  exact (rate_bound (S.length t) a.w s).trans ((div_le_self h (S.length t)).trans (by linarith))

theorem change (a : Profile) (k : 0 < η) (c : 1 ≤ C) {i : ℕ} (e : i ≤ 4) :
    Control amp (fun (S : Strip a η C) x t s => Chart.change i (S.len t) (S.P.move x t) s) :=
  (move a k c).neg.right (jet a η C e)

theorem jacobian (a : Profile) (k : 0 < η) (c : 1 ≤ C) :
    Control one (fun (S : Strip a η C) x t s => jac (S.len t) (S.P.move x t) s) :=
  (Control.constant a η C 1).add (change a k c (by decide : 1 ≤ 4)).bounded

theorem reciprocal (a : Profile) (k : 0 < η) (c : 1 ≤ C) :
    Control one (fun (S : Strip a η C) x t s => (jac (S.len t) (S.P.move x t) s)⁻¹) :=
  (jacobian a k c).inv fun S _ hx => S.jacobian hx

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.change
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.jacobian
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.reciprocal
