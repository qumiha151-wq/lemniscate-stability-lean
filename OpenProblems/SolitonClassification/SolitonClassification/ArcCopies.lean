import SolitonClassification.ArcRealize
import SolitonClassification.ArcInside

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {m : Marked} {c : ClosedUnitFrenetCurve} {S T : Set ℂ}

theorem transformed_curve (m : Marked) (j : Bool) {a : ℂ} (ha : a≠0) (b : ℂ) :
    ∃ c : ClosedUnitFrenetCurve, SelfSimilar c ∧
      Set.range (pos c)=sim j a b '' Set.range (pos m.curve) := by
  let f := sim j a b ∘ pos m.curve
  let z := f ∘ label 0 ‖a‖⁻¹
  have v := norm_pos_iff.mpr ha
  have h := inv_ne_zero v.ne'
  let n := (signed (j,true) m).shift 0 v
  have df := (regular m).transformed j ha b
  have d : Regular z 1 := by
    have k := df.labelled 0 h
    rw [abs_of_pos (inv_pos.mpr v),mul_one,inv_mul_cancel₀ v.ne'] at k
    exact k
  have r : Turns z n.curve.k := by
    have t := ((pos_turns m.curve).transformed (regular m) j a b).labelled df 0 ‖a‖⁻¹
    have e : n.curve.k=(fun s => ‖a‖⁻¹*(sign j*m.curve.k (label 0 ‖a‖⁻¹ s))) := by
      funext s
      change (hand (j,true)*(way (j,true)*m.curve.k
        (way (j,true)*old 0 ‖a‖ s)))/‖a‖=_
      have q : way (j,true)=1 := by simp [way,sign]
      rw [q,one_mul,one_mul,hand,old,label,div_eq_inv_mul,div_eq_inv_mul]
    rw [e]
    exact t
  have p : Function.Periodic z n.curve.period := by
    have k : Function.Periodic f m.curve.period :=
      fun t => congrArg (sim j a b) (pos_periodic m.curve t)
    intro s
    change f (label 0 ‖a‖⁻¹ (s+‖a‖*m.curve.period))=f (label 0 ‖a‖⁻¹ s)
    rw [label,label,zero_add,zero_add,mul_add,inv_mul_cancel_left₀ v.ne',k]
  obtain ⟨c,e,g⟩ := construct_curve d r p
  refine ⟨c,g,?_⟩
  rw [e,←Set.range_comp]
  exact (same_range (z:=f) (w:=z) (s:=0) h rfl).symm

def realized (S : Set ℂ) :=
  ∃ c, SelfSimilar c ∧ Set.range (pos c)=S

theorem related_realized (h : realized S) (d : Related S T) : realized T := by
  obtain ⟨c,g,rfl⟩ := h
  obtain ⟨j,a,b,ne,rfl⟩ := d
  obtain ⟨r,l,u,w,k⟩ := (three_criteria c).2.2.mpr g
  exact transformed_curve (⟨c,r,l,u,w,k⟩ : Marked) j ne b

theorem subset_realized (h : realized S) (d : Set.range (pos c) ⊆ S) :
    SelfSimilar c ∧ Set.range (pos c)=S := by
  obtain ⟨p,g,rfl⟩ := h
  obtain ⟨r,l,u,w,k⟩ := (three_criteria p).2.2.mpr g
  exact contained (m:=⟨p,r,l,u,w,k⟩) d

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.transformed_curve
#print axioms ClosedSimilarity.ShapeMoments.Shooting.related_realized
#print axioms ClosedSimilarity.ShapeMoments.Shooting.subset_realized
