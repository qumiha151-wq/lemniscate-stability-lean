import SolitonClassification.Limits.RotationLimit
import SolitonClassification.Limits.AllGaps

/-! # A period formula valid with infinitely many returns to the origin -/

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

theorem cyclic_variation {u : ℕ → ℝ} {L : ℝ} (e : Y 0=0)
    (h : ∀ n, (p n).SupportLap (u n)) (l : Tendsto u atTop (𝓝 L)) :
    0<L ∧ Returns Y W L (W L/W 0) ∧
      Summable (fun g : gaps Y 0 L => |radius W g.val.2-radius W g.val.1|) ∧
      variationOnFromTo (reach Y W) univ 0 L =
        D*∑' g : gaps Y 0 L, |radius W g.val.2-radius W g.val.1| := by
  have k : Chain Y W := ⟨Profile.full_trace a,e⟩
  have i := a.positive_period e l (fun n => (h n).positive) (fun n => (p n).w_period (h n))
  have r := a.support_returns h l i
  exact ⟨i,r,k.variation_all i.le e (by simpa only [zero_add,e,mul_zero] using r.yp 0)⟩

theorem closed_variation {L : ℝ} (e : Y 0=0)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 L)) :
    Summable (fun g : gaps Y 0 L => |radius W g.val.2-radius W g.val.1|) ∧
      variationOnFromTo (reach Y W) univ 0 L =
        D*∑' g : gaps Y 0 L, |radius W g.val.2-radius W g.val.1| := by
  have k : Chain Y W := ⟨Profile.full_trace a,e⟩
  have g := Profile.closed_trace a l
  exact k.variation_all g.positive.le e (by simpa only [zero_add,e] using g.yp 0)

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.cyclic_variation
#print axioms ClosedSimilarity.Limits.Convergence.closed_variation
