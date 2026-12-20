import SolitonClassification.Sheets.SegmentSolution

/-! # Sampled long arcs are evaluated by the smooth lifted endpoint -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
variable {p : Profile} (g : p.slow.Chart)

theorem whole_solution (k : Safe g) {d θ : ℝ} (v : At p d θ) (r : ℝ) (m : ℕ) :
    Shot θ (controls p m,frameAt g r d) (2*m:ℕ) (frameAt g r (Cycles.duration p m+d)) := by
  have y (s : ℝ) (f : Wave) : (turnSampler θ).pick (2*m:ℕ) s f=
      atPhase f (p.slow.rate*Cycles.duration p m*s+θ) := by rw [rate_duration];rfl
  exact ⟨_,actual_solution g k v r _ _ _ y,by rw [chartArc,mul_one]⟩

theorem Shot.unique {θ : ℝ} {w : Launch} {j : Index} {x y : Frame}
    (u : Shot θ w j x) (v : Shot θ w j y) : x=y := by
  obtain ⟨_,h,rfl⟩ := u
  exact v.end_eq h

theorem at_endpoint {θ : ℝ} {a : Launch} {G : ReturnMap} (v : Ready θ a G)
    {w : ℕ → Launch} {m : ℕ → ℕ} {y : ℕ → Frame}
    (h : Tendsto w atTop (𝓝 a)) (l : Tendsto m atTop atTop)
    (e : ∀ᶠ n in atTop, Shot θ (w n) (m n) (y n)) :
    ∀ᶠ n in atTop, G (w n) (m n)=y n := by
  obtain ⟨N,t⟩ := v.shots
  filter_upwards [h.eventually t,l.eventually (eventually_ge_atTop N),e] with n r s u
  exact (r _ (by exact_mod_cast s)).unique u
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.whole_solution
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.at_endpoint
