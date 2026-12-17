import SolitonClassification.Contact.Charts
import SolitonClassification.Contact.Cover

/-! Comparison of arbitrary images and counting double labels on a primitive traversal. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

open Shooting Images
variable {q : Quad} {L : ℝ} {S T : Set ℂ}

/-- A length is normalized before applying the similarity. Repeated
coverings are allowed. -/
def Presented (L : ℝ) (S : Set ℂ) :=
  ∃ q, Canonical (attach q L) ∧ Related (picture q) S

theorem realized_iff (S : Set ℂ) : realized S ↔ ∃ L, Presented L S := by
  constructor
  · intro a
    obtain ⟨q,h,k⟩ := ((all_images S).mp a).exists
    obtain ⟨L,f⟩ := h.1.1
    exact ⟨L,q,f,k⟩
  · rintro ⟨L,q,e,g⟩
    obtain ⟨c,w,u⟩ := candidate_realization (q:=q) ⟨L,e⟩
    exact related_realized ⟨c,w,u.symm⟩ g

theorem Presented.copy (p : Presented L S) (r : Related S T) : Presented L T := by
  obtain ⟨q,e,d⟩ := p
  exact ⟨q,e,d.trans r⟩

theorem anchored_path (d : Canonical (attach q L)) :
    ∃ m : Marked, m.Standard ∧ m.curve.period=L ∧ point q=pos m.curve := by
  obtain ⟨m,h,e⟩ := ((Shooting.classification _).mp d).exists
  have t := point_anchor h.toAnchored
  rw [e,cut_attach] at t
  exact ⟨m,h,congrFun e 0,t⟩

theorem plain (d : Canonical (attach q L)) :
    ∃ Z : Drawing, Z.L=L ∧ Z.z=point q := by
  obtain ⟨m,h,a,b⟩ := anchored_path d
  let Z : Drawing := ⟨m,box h.toAnchored h.reduced (le_refl _),pos m.curve,1,1,abs_one,
    regular m,by simpa only [one_mul] using pos_turns m.curve,pos_periodic _⟩
  exact ⟨Z,a,b.symm⟩

theorem Presented.draw (p : Presented L S) :
    ∃ Z : Drawing, Z.L=L ∧ Set.range Z.z=S := by
  obtain ⟨q,e,j,a,b,v,rfl⟩ := p
  obtain ⟨m,h,r,u⟩ := anchored_path e
  let Z : Drawing := ⟨m,box h.toAnchored h.reduced (le_refl _),sim j a b ∘ pos m.curve,‖a‖*1,
    Shooting.sign j,by cases j <;> norm_num [Shooting.sign],(regular m).transformed j v b,
    (pos_turns m.curve).transformed (regular m) j a b,
    fun t => congrArg (sim j a b) (pos_periodic m.curve t)⟩
  refine ⟨Z,r,?_⟩
  rw [picture,u,←Set.range_comp]

end

section

open Shooting Images

variable {C L M : ℝ} {n : ℕ} {S T : Set ℂ} {q : Quad}

theorem Universal.double (u : Universal C n) (Z : Drawing) :
    (crossings Z.z Z.L).encard ≤ (↑(budget C n Z.L Z.L):ℕ∞) := by
  apply le_trans _ (u.valid Z Z)
  apply encard_mono
  rintro ⟨s,t⟩ ⟨b,c,h,j⟩
  refine ⟨⟨h,?_⟩,b,c⟩
  rintro ⟨r,e,g⟩
  rw [div_self Z.positive.ne',←abs_one] at e
  rcases abs_eq_abs.mp e with rfl|rfl
  · apply j
    intro x
    change Z.z (x+(s-t))=Z.z x
    rw [show x+(s-t)=s+1*(x-t) by ring]
    exact (g x).symm
  · exact no_reflection Z.reg (s+t) (fun x => by
      rw [show s+t+ -1*x=s+ -1*(x-t) by ring]
      exact g x)

theorem Universal.primitive (u : Universal C n) (d : Primitive q L) :
    (pairs (point q) L).encard ≤ (↑(budget C n L L):ℕ∞) := by
  obtain ⟨Z,r,s⟩ := plain d.1
  have a := u.double Z
  rw [r,s] at a
  have o (t : ℝ) (h : 0<t) (w : Function.Periodic (point q) t) : L≤t := by
    rw [primitive_position d t h] at w
    exact d.2 ((unique_cover d t).mpr w)
  apply le_trans _ a
  apply encard_mono
  rintro ⟨s,t⟩ ⟨⟨i,j⟩,⟨k,l⟩,e,r⟩
  refine ⟨⟨i,j.le⟩,⟨k,l.le⟩,e,fun g => ?_⟩
  change Function.Periodic (point q) (s-t) at g
  change s≠t at r
  change 0≤s at i
  change s<L at j
  change 0≤t at k
  change t<L at l
  rcases lt_or_gt_of_ne r with v|v
  · linarith only [i,l,o _ (by linarith : 0< -(s-t)) g.neg]
  · linarith only [j,k,o _ (sub_pos.mpr v) g]

theorem Universal.distinct (u : Universal C n) (d : Presented L S) (f : Presented M T)
    (ne : S≠T) : (S ∩ T).encard ≤ (↑(budget C n L M):ℕ∞) := by
  obtain ⟨Z,rfl,rfl⟩ := d.draw
  obtain ⟨W,rfl,rfl⟩ := f.draw
  let key := fun p : ℝ × ℝ => Z.z p.1
  have b : Set.range Z.z ∩ Set.range W.z ⊆ key '' markedPairs Z W := by
    rintro x ⟨⟨s,a⟩,⟨t,b⟩⟩
    obtain ⟨i,k,h⟩ := Z.cycle.exists_mem_Ico₀ Z.length_pos s
    obtain ⟨j,l,g⟩ := W.cycle.exists_mem_Ico₀ W.length_pos t
    rw [h] at a
    rw [g] at b
    refine ⟨(i,j),⟨⟨a.trans b.symm,?_⟩,⟨k.1,k.2.le⟩,l.1,l.2.le⟩,a⟩
    rintro ⟨p,e,v⟩
    have q : p≠0 := abs_pos.mp (e.symm ▸ div_pos W.positive Z.positive)
    apply ne
    apply same_range (s:=i-p*j) q
    funext y
    rw [v,Function.comp_apply,label]
    congr 1
    dsimp
    ring
  exact (encard_mono b).trans ((encard_image_le _ _).trans (u.valid Z W))

end

end ClosedSimilarity.ShapeMoments.Contact
