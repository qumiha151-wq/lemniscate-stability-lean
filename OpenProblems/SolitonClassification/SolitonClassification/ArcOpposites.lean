import SolitonClassification.ArcSigned

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {m : Marked} {q : Quad} {c : ClosedUnitFrenetCurve}
  {s : ℝ} {i : Direction}

theorem new_direction (a : m.Standard) (h : (signed i m).TopAt s) :
    HasDirection m.curve (cut ((signed i m).shift s one_pos).signature) i := by
  refine ⟨_,signed_standard i m a h,rfl,-s,way i,way_ne i,way_positive i,fun t => ?_⟩
  change m.curve.k t=way i*(hand i*((hand i*
    (way i*m.curve.k (way i*old s 1 (-s+way i*t))))/1))
  rw [old,div_one,div_one,add_neg_cancel_left,twice,twice_hand,twice]

theorem direction_candidate (d : SelfSimilar c) (e : HasDirection c q i) :
    q∈Candidates (Set.range (pos c)) := by
  obtain ⟨n,b,rfl,u,v,nz,_,t⟩ := e
  refine ⟨⟨n.signature 0,?_⟩,?_⟩
  · rw [attach_cut]
    exact (canonical_iff b.toAnchored).mpr b
  · rw [picture_anchor b.toAnchored]
    exact (related_rates (regular n) (regular_self d) (pos_turns _) (pos_turns _)
      (pos_periodic _) (pos_periodic _) n.curve.period_pos c.period_pos).mpr ⟨i.1,u,v,nz,t⟩

theorem direction_basis (a : m.Standard) (i : Direction) :
    ∃! q, HasDirection m.curve q i := by
  obtain ⟨s,h⟩ := (signed i m).top_exists
  have j := new_direction a h
  exact ⟨_,j,fun _ d => direction_unique d j⟩

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.new_direction
#print axioms ClosedSimilarity.ShapeMoments.Shooting.direction_candidate
#print axioms ClosedSimilarity.ShapeMoments.Shooting.direction_basis
