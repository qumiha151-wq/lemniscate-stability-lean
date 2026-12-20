import SolitonClassification.Ray.ParameterContinuity

/-! # Uniform terminal conditions on the closed set of radial solutions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure Design (L a m q c δ H : ℝ) : Prop where
  bench : Bench L a m q
  width : 0 < c
  margin : 0 < δ
  large : L ≤ H
  late : limitTime L a q < H
  turn : ∀ R ≥ H, ∀ x : Shot, Near x (L^3) m → Mark x L R q → Turn x L R q c
  ready : ∀ z : Run L q c, H ≤ z.R → z.Ready δ
  signed : ∀ z : Run L q c, H ≤ z.R → Near z.x (L^3) m →
    ∀ σ : ℝ, σ^2 = 1 → σ*z.x.F 0 = a/1000 → σ*z.β < -δ
namespace Bench

variable {L a m q : ℝ} (b : Bench L a m q)
include b

theorem design : ∃ c δ H : ℝ, Design L a m q c δ H := by
  obtain ⟨c,p,_,h⟩ := b.transition
  obtain ⟨A,g⟩ := eventually_atTop.1 h
  obtain ⟨δ,B,d,_,w⟩ := b.launch.middle b.scale
  obtain ⟨C,j⟩ := Run.ready_after L q p d
  let H := max (max L (limitTime L a q + 1)) (max (max A B) C)
  have y : L ≤ H ∧ limitTime L a q + 1 ≤ H := max_le_iff.mp (le_max_left _ _)
  have v : max A B ≤ H ∧ C ≤ H := max_le_iff.mp (le_max_right _ _)
  refine ⟨c,δ,H,b,p,d,y.1,by linarith [y.2],?_,?_,?_⟩
  · exact fun R hR => g R ((max_le_iff.mp v.1).1.trans hR)
  · exact fun z hR => j z (v.2.trans hR)
  · exact fun z hR n σ s f =>
      w z.R ((max_le_iff.mp v.1).2.trans hR) z.x n z.passage.mark.toStrip σ s f

end Bench

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Bench.design
