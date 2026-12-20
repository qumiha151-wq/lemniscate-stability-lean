import SolitonClassification.Sheets.ParameterLimit

/-! # All bounded offsets of a given return converge to its unique crossing label -/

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
variable {s : Series} {d a o u v : ℕ → ℝ} {l m : ℕ → ℕ}
    {σ t θ T x y : ℝ} {k N r : ℕ}

theorem Return.fractional (w : s.Return σ t l o N r k) (p : s.LaunchAt σ t θ a d)
    (q : s.Many m T) :
    s.Pairing θ a (s.phaseShift (s.nextWave d m) span)
      (a+o) (s.nextWave (s.nextWave d m) l) (modelEnd σ t T 0) (r/(N:ℝ)) := by
  have j : Tendsto (0:ℕ → ℝ) atTop (𝓝 0) := tendsto_const_nhds
  simpa only [add_zero] using return_pair p.sign p.ratio p.zero p.start p.crest
    w.turns w.angle w.positive w.closes q j

theorem Return.limits (w : s.Return σ t l o N r k) (p : s.LaunchAt σ t θ a d)
    (q : s.Many m T) (j : x∈Icc (-crest) crest) (i : (r:ℝ)/N∈Ioo (0:ℝ) 1)
    (L : Tendsto u atTop (𝓝 x)) (M : Tendsto v atTop (𝓝 y))
    (e : ∀ᶠ n in atTop, s.meet (s.phaseShift (s.nextWave d m) span)
      (s.nextWave (s.nextWave d m) l) n (u n) (v n)) :
    x∈Ioo (-crest) crest ∧ label x=(r:ℝ)/N ∧ y=x := by
  have b := w.fractional p q
  apply limiting_pair j i
  apply limit_hit (left_centered b.left) (b.right.centered b.gap) b.left.live L M
  filter_upwards [w.matchAngle,e] with n a₁ a₂
  exact (hit_iff p.zero (same_rigid a₁) _ _).mpr a₂

theorem Return.crosses (w : s.Return σ t l o N r k) (p : s.LaunchAt σ t θ a d)
    (q : s.Many m T) (i : (r:ℝ)/N∈Ioo (0:ℝ) 1) :
    ∃ x∈Ioo (-crest) crest, label x=(r:ℝ)/N ∧
      s.Crosses (s.phaseShift (s.nextWave d m) span) (s.nextWave (s.nextWave d m) l) x := by
  obtain ⟨x,⟨a,b⟩,_⟩ := label_exists i
  exact ⟨x,a,b,w.intersection p q (tendsto_const_nhds (x:=(0:ℝ))) a b⟩

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Return.limits
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Return.crosses
