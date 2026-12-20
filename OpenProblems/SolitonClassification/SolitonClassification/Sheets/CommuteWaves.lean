import SolitonClassification.Sheets.PassageExistence

/-! # A long segment commutes with every fixed number of waves -/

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
namespace Series

variable {s : Series} {m : ℕ → ℕ} {a b d : ℕ → ℝ} {θ : ℝ}
    {z w : Frame} {G : ℕ → Frame → Frame} {A : Frame →L[ℝ] Frame} {B : Frame → Frame}
    (v : s.Passage θ m b z w G A B) (f : s.Sampled d θ)
    (h : Tendsto (s.atFrame a d) atTop (𝓝 z))

include v f h

theorem Passage.target : Tendsto (s.atFrame (a+b) (s.nextWave d m)) atTop (𝓝 w) :=
  (v.image h).congr' (v.follow f h)

theorem Passage.commute {J K R S : Window}
    (p : Windows θ z J K) (r : Windows θ w R S) (j : ℕ) :
    ∀ᶠ n in atTop, G n ((s.moveBy J K n)^[j] (s.atFrame a d n))=
      (s.moveBy R S n)^[j] (G n (s.atFrame a d n)) := by
  have e := v.follow (s.next_launch f (fun _ => j)) (s.first_order p f h j).1
  have u := s.iterate_eq r (s.next_launch f m) (v.target f h) j
  rw [s.advance_add] at e u
  simp_rw [Nat.add_comm j] at e
  filter_upwards [s.iterate_eq p f h j,e,u,v.follow f h] with n q l i x
  rw [q,l,x,i]

theorem Passage.velocity {J K R S : Window}
    (p : Windows θ z J K) (r : Windows θ w R S) : A (tangentStep z)=tangentStep w := by
  have i := p.pulse s.high s.limit
  have j := r.pulse s.high s.limit
  apply tendsto_nhds_unique ((v.regular.first (i.stays h) h).apply (i.step h))
  apply (j.step (v.image h)).congr'
  filter_upwards [v.commute f h p r 1] with n l
  exact congrArg (fun y => s.H n • (y-G n (s.atFrame a d n))) l.symm

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Passage.commute
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Passage.velocity
