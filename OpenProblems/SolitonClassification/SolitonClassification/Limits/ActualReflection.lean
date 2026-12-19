import SolitonClassification.Limits.ReflectionRigidity
import SolitonClassification.Limits.TwoRootsLimit

/-! # Reflection in any crest chart for genuine single-cycle curves -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem single_symmetric (j : ∀ n, (p n).TwoRoots) (g : ∀ n, (p n).slow.Chart) :
    ∀ᶠ n in atTop, Phased.path (p n) (g n)=Phased.mirror (Phased.path (p n) (g n)) := by
  obtain ⟨q,h,v⟩ := a.near_circle j
  have w : Phased.Near (fun n => Phased.path (p n) (g n)) (Phased.circle q) :=
    fun δ d => (v δ d).mono fun n s t => s ((g n).time t)
  exact Phased.single_reflection a.rate_infinite h w (fun n => Phased.actual _ _)
    (fun n => ((p n).single_iff (g n)).mpr (j n))

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.single_symmetric
