import SolitonClassification.ArcIncluded
import SolitonClassification.ArcLocalLaw

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images ClosedUnitFrenetCurve
variable {c : ClosedUnitFrenetCurve} {m : Marked}

theorem closed_law (c : ClosedUnitFrenetCurve) (a b u v : ℝ) :
    IsClosed {t | at_point c a b u v t} := by
  unfold at_point
  apply isClosed_eq
  · rw [c.positionForce_eq]
    exact c.continuous_force
  have x : Continuous c.x := continuous_iff_continuousAt.mpr fun t => (c.dx t).continuousAt
  have y : Continuous c.y := continuous_iff_continuousAt.mpr fun t => (c.dy t).continuousAt
  have p : Continuous c.tx := continuous_iff_continuousAt.mpr fun t => (c.dtx t).continuousAt
  have q : Continuous c.ty := continuous_iff_continuousAt.mpr fun t => (c.dty t).continuousAt
  unfold normalSupport tangentSupport
  fun_prop

theorem inside_law (g : Set.range (pos c) ⊆ Set.range (pos m.curve)) :
    Fits c m.dil m.rot m.vx m.vy := by
  intro t
  by_contra e
  have b := closed_law c m.dil m.rot m.vx m.vy
  obtain ⟨x,h,s,r,u,d⟩ := matching_arc (regular m) (pos_periodic _) m.curve.period_pos
    g b.isOpen_compl ⟨t,e⟩
  exact h (local_law u d)

theorem contained (g : Set.range (pos c) ⊆ Set.range (pos m.curve)) :
    SelfSimilar c ∧ Set.range (pos c)=Set.range (pos m.curve) := by
  have d := marked_flow (⟨c,m.dil,m.rot,m.vx,m.vy,inside_law g⟩ : Marked)
  refine ⟨d,?_⟩
  rcases same_or_finite (regular_self d) (regular m) (pos_periodic _)
    (pos_periodic _) c.period_pos m.curve.period_pos with h|h
  · exact h
  · rw [inter_eq_left.mpr g] at h
    exact (infinite_image (regular_self d) h).elim

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.closed_law
#print axioms ClosedSimilarity.ShapeMoments.Shooting.inside_law
#print axioms ClosedSimilarity.ShapeMoments.Shooting.contained
