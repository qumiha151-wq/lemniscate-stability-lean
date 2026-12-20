import SolitonClassification.Sheets.FastWindow

/-! # Physical arcs realize the divided short-time endpoints -/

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

theorem window_solution (k : Safe g) {d θ : ℝ} (v : At p d θ) (a r : ℝ) :
    (probe θ r).Solves (drive (windowForce r) p.H⁻¹) (admissibleAt r)
      ⊤ (forcingOf p) (frameAt g a d) (chartArc g d a (windowTime p r)) := by
  have j (t : ℝ) : (forcingOf p,chartArc g d a (windowTime p r) t)∈admissibleAt r :=
    admissible g k (r*√2) a _
  refine ⟨by rw [chartArc,mul_zero,zero_add],fun s _ => j s,?_⟩
  intro s _
  have e := (frame_d g a (windowTime p r*s+d)).scomp s
    (((hasDerivAt_id' s).const_mul (windowTime p r)).add_const d)
  rw [mul_one,v.gain,v.velocity,←mul_assoc,rate_time] at e
  have i : (input p (r*√2),chartArc g d a (windowTime p r) s)∈tube := j s
  rw [drive,map_smul,show windowForce r (forcingOf p,chartArc g d a (windowTime p r) s)=
    force4 (input p (r*√2),chartArc g d a (windowTime p r) s) from rfl,probe,input,
    read_at _ _ _ _ (local_at θ r ⊤ s) _ _ _ _ _ i,←scale_vel,smul_smul]
  exact e.hasDerivWithinAt

theorem window_end (k : Safe g) {d θ : ℝ} (v : At p d θ) {a r : ℝ} {J : Window}
    (l : Gives (probe θ r) (windowForce r) (admissibleAt r) J
      ((p.H⁻¹,forcingOf p),frameAt g a d)) :
    flow J p.H⁻¹ (forcingOf p) (frameAt g a d)=frameAt g a (windowTime p r+d) := by
  have u := l.endpoint (admissible_open r) (window_cd r) (window_solution g k v a r)
  rwa [chartArc,mul_one,eq_comm] at u
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.window_end
