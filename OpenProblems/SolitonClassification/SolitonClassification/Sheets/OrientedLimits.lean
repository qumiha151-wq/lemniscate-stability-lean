import SolitonClassification.Sheets.PairedProfile

/-! # Reversal preserves both limiting derivative formulas -/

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

open LocalArc

structure Moving (f : ℕ → Track) (z : Frame) : Prop where
  diff : ∀ᶠ n in atTop, Differentiable ℝ (f n).X ∧ Differentiable ℝ (f n).Y
  speed : ∀ t : ℝ,
    Tendsto (fun x => deriv (f x.1).X x.2) (focus t) (𝓝 (factor z*M t^2)) ∧
    Tendsto (fun x => deriv (f x.1).Y x.2) (focus t) (𝓝 (factor z*V t))

variable {f : ℕ → Track} {z : Frame}

theorem Located.moving {s : Series} {θ : ℝ} {a d β : ℕ → ℝ} (h : s.Located θ a d β z)
    (o : ℕ → ℂ) : Moving (s.lane θ a d β o) z :=
  ⟨lane_diff h.zero h.sample,h.speed o⟩

theorem Moving.backwards (h : Moving f z) : Moving (reverse f) z := by
  constructor
  · filter_upwards [h.diff] with n w
    exact ⟨fun x => (Track.reverse_d (w.1 (-x)).hasDerivAt).differentiableAt,
      fun x => (Track.reverse_d (w.2 (-x)).hasDerivAt).differentiableAt⟩
  intro t
  obtain ⟨p,q⟩ := h.speed (-t)
  rw [(origin_symmetry t).1,neg_sq] at p
  rw [(origin_symmetry t).2] at q
  have w := (show Tendsto Prod.fst (focus t) atTop from tendsto_fst).eventually h.diff
  constructor
  · exact (p.comp (reflect_focus t)).congr' (w.mono fun x i =>
      (Track.reverse_d (i.1 (-x.2)).hasDerivAt).deriv.symm)
  · exact (q.comp (reflect_focus t)).congr' (w.mono fun x i =>
      (Track.reverse_d (i.2 (-x.2)).hasDerivAt).deriv.symm)

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.moving
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Moving.backwards
