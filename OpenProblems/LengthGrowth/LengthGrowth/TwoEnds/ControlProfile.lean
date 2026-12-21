import LengthGrowth.TwoEnds.InverseVariation

/-! # Uniform estimates for the truncated background and its drift -/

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

include h

theorem baseJet (η C : ℝ) {i : ℕ} (hi : i ≤ 4) :
    Control one (fun (S : Strip a η C) _ t s => iteratedDeriv i (truncated a (S.len t)) s) := by
  obtain ⟨B,e,p⟩ := truncated_jet_compare h
  exact Control.independent _ (fun S => truncated_jet_cont a S.len_cont S.length i) e
    fun S t _ s hs => (p _ (S.length t) i hi s hs.1).1

theorem base (η C : ℝ) :
    Control one (fun (S : Strip a η C) _ t s => truncated a (S.len t) s) := by
  simpa only [iteratedDeriv_zero] using baseJet h η C (by decide : 0 ≤ 4)

theorem slope (η C : ℝ) :
    Control one (fun (S : Strip a η C) _ t s => deriv (truncated a (S.len t)) s) := by
  simpa only [iteratedDeriv_one] using baseJet h η C (by decide : 1 ≤ 4)

theorem second (η C : ℝ) :
    Control one (fun (S : Strip a η C) _ t s => deriv (deriv (truncated a (S.len t))) s) := by
  simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero]
    using baseJet h η C (by decide : 2 ≤ 4)

theorem background (η C : ℝ) :
    Control one (fun (S : Strip a η C) _ t s => Quarter.G (truncated a (S.len t)) s) := by
  obtain ⟨A,_,_,p⟩ := state_ball h
  refine Control.independent _ (fun S => truncated_G_cont a S.len_cont S.length)
    (show 0 < |A|+1 by positivity) ?_
  intro S t _ s hs
  have v := p _ (S.length t) s hs
  rw [Metric.mem_closedBall,dist_zero_right] at v
  rw [← (sample_entries _ _).2.2.2,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (v.trans ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one)))

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.baseJet
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.background
