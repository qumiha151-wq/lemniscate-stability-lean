import SolitonClassification.Counting.AxialGrowth

/-! # Changing stress-angle reference preserves the small-clock estimates -/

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

namespace Counting
open Series

variable {s : Series} {a d b : ℕ → ℝ} {z w : Frame} {θ α : ℝ}

theorem Station.base (k : Station s a d θ z) : Tendsto (s.atFrame a d) atTop (𝓝 z) := by
  have h := k.near (fun _ => 0) (time_small s 0)
  exact h.congr fun n => by rw [atFrame,shift,arcTime,time_zero,zero_add];rfl

theorem Station.rotate (k : Station s a d θ z) (p : Tendsto b atTop (𝓝 α))
    (h : Tendsto (s.atFrame (a+b) d) atTop (𝓝 w)) (i : 0<w.1.2) :
    Station s (a+b) d θ w := by
  have u (r : ℕ → ℝ) (m : Tendsto (s.atFrame a r) atTop (𝓝 z)) :
      Tendsto (s.atFrame (a+b) r) atTop (𝓝 (z-((0:Body),α))) := by
    apply (m.sub ((tendsto_const_nhds (x:=(0:Body))).prodMk_nhds p)).congr
    intro n
    rw [atFrame,atFrame,Pi.add_apply,frame_offset]
  have e := tendsto_nhds_unique h (u _ k.base)
  exact ⟨k.sample,k.zero,i,fun x l => by rw [e];exact u _ (k.near x l)⟩

theorem Station.bounded (k : Station s a d θ z) {x β : ℕ → ℝ} {L : ℝ}
    (u : Tendsto β atTop (𝓝 z.2)) (h : Tendsto (clockAt s x) atTop (𝓝 0))
    (l : Tendsto (fun n => longitudinal s θ a d β n (x n)) atTop (𝓝 L)) :
    ∃ R, ∀ᶠ n in atTop, x n∈Icc (-R) R := by
  obtain ⟨_,b,v⟩ := k.mean u h
  have f := Series.factor_pos k.live
  exact bounded_phase f (mul_pos f γ_pos) b v
    (l.abs.eventually_le_const (show |L| < |L|+1 by linarith))

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Station.rotate
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Station.bounded
