import SolitonClassification.Counting.MeanDisplacement

/-! # Local derivative data at an inflection, including both orientations. -/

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

open LocalArc

variable {f g : ℕ → Track} {x y H : ℕ → ℝ} {B C : ℝ}

structure FlatSpeed (f : ℕ → Track) (H : ℕ → ℝ) (B : ℝ) : Prop where
  diff : ∀ᶠ n in atTop, Differentiable ℝ (f n).X ∧ Differentiable ℝ (f n).Y
  vertical : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) →
    Tendsto (fun n => deriv (f n).Y (u n)) atTop (𝓝 B)
  horizontal : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) →
    ∃ P Q : ℕ → ℝ, Tendsto P atTop (𝓝 B) ∧ Tendsto Q atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, deriv (f n).X (u n)=P n*u n^2+(H n)⁻¹*Q n

theorem FlatSpeed.back (h : FlatSpeed f H B) : FlatSpeed (Series.reverse f) H B := by
  constructor
  · filter_upwards [h.diff] with n e
    exact ⟨fun t => (Track.reverse_d (e.1 (-t)).hasDerivAt).differentiableAt,
      fun t => (Track.reverse_d (e.2 (-t)).hasDerivAt).differentiableAt⟩
  · intro u v
    apply (h.vertical (-u) (by simpa using! v.neg)).congr'
    filter_upwards [h.diff] with n w
    exact (Track.reverse_d (w.2 (-(u n))).hasDerivAt).deriv.symm
  · intro u v
    obtain ⟨P,Q,p,q,e⟩ := h.horizontal (-u) (by simpa using! v.neg)
    refine ⟨P,Q,p,q,?_⟩
    filter_upwards [h.diff,e] with n w b
    refine (Track.reverse_d (w.1 (-(u n))).hasDerivAt).deriv.trans ?_
    simpa only [Pi.neg_apply,neg_sq] using b

theorem FlatSpeed.along_y (h : FlatSpeed f H B) (v : Tendsto x atTop (𝓝 0)) :
    ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 B) ∧
      ∀ᶠ n in atTop, (f n).Y (x n)-(f n).Y 0=U n*x n := by
  obtain ⟨u,a,_,e⟩ := small_mean (fun n => (f n).Y) (h.diff.mono fun _ z => z.2) v
  exact ⟨_,h.vertical u a,e⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.FlatSpeed.back
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.FlatSpeed.along_y
