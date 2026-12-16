import SolitonClassification.ArcPictures

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
abbrev Direction := Bool × Bool

def HasDirection (c : ClosedUnitFrenetCurve) (q : Quad) (i : Direction) :=
  ∃ m : Marked, m.Standard ∧ cut m.signature=q ∧
    ∃ s r : ℝ, r≠0 ∧ (0<r ↔ i.2=true) ∧
      ∀ t, c.k t=r*(sign i.1*m.curve.k (s+r*t))

variable {c : ClosedUnitFrenetCurve} {q p : Quad} {i : Direction}

theorem has_direction (d : SelfSimilar c)
    (e : q∈Candidates (Set.range (pos c))) : ∃ i, HasDirection c q i := by
  obtain ⟨m,a,rfl⟩ := standard_of_quad e.1
  have k := e.2
  rw [picture_anchor a.toAnchored] at k
  obtain ⟨j,s,r,h,f⟩ := (related_rates (regular m) (regular_self d)
    (pos_turns _) (pos_turns _) (pos_periodic _) (pos_periodic _)
    m.curve.period_pos c.period_pos).mp k
  exact ⟨(j,decide (0<r)),m,a,rfl,s,r,h,by simp,f⟩

theorem direction_unique (a : HasDirection c q i) (b : HasDirection c p i) : q=p := by
  obtain ⟨m,h,rfl,s,r,hr,u,j⟩ := a
  obtain ⟨n,k,rfl,t,d,hd,v,e⟩ := b
  have pos : 0<d/r := by
    by_cases g : 0<d
    · exact div_pos g (u.mpr (v.mp g))
    · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt g) hd)
        (lt_of_le_of_ne (le_of_not_gt (fun i => g (v.mpr (u.mp i)))) hr)
  refine loose_invariants h k ⟨s-t*r/d,d/r,pos,fun x => ?_⟩
  have f := (e ((x-t)/d)).symm.trans (j _)
  rw [mul_div_cancel₀ _ hd,add_sub_cancel] at f
  rw [show s-t*r/d+x/(d/r)=s+r*((x-t)/d) by rw [div_div_eq_mul_div];ring]
  rw [div_div_eq_mul_div,eq_div_iff hd]
  apply mul_right_cancel₀ (sign_ne i.1)
  linear_combination f

theorem four_directions (d : SelfSimilar c) :
    (Candidates (Set.range (pos c))).encard ≤ ↑(4:ℕ) := by
  classical
  choose! tag ht using fun q (e : q∈Candidates (Set.range (pos c))) => has_direction d e
  have inj : InjOn tag (Candidates (Set.range (pos c))) := by
    intro p hp q hq e
    exact direction_unique (ht p hp) (e.symm ▸ ht q hq)
  have k := encard_le_encard_of_injOn (mapsTo_univ _ _) inj
  refine k.trans (le_of_eq ?_)
  rw [Set.encard_eq_coe_toFinset_card]
  simp [Direction,Fintype.card_prod]

theorem at_most_four (S : Set ℂ) : (Candidates S).encard ≤ ↑(4:ℕ) := by
  rcases (Candidates S).eq_empty_or_nonempty with h|⟨q,h⟩
  · simp [h]
  obtain ⟨c,g,e⟩ := candidate_realization h.1
  have j := h.2
  rw [e] at j
  rw [←candidates_same j]
  exact four_directions g

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.has_direction
#print axioms ClosedSimilarity.ShapeMoments.Shooting.direction_unique
#print axioms ClosedSimilarity.ShapeMoments.Shooting.four_directions
#print axioms ClosedSimilarity.ShapeMoments.Shooting.at_most_four
