import SolitonClassification.Mirror.ShapeLabel

/-! # Every nonshort mirror image has at least one of the four oriented labels -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem mirror_sign {δ s : ℝ} {p : Profile} (d : 0<δ) (v : δ≤p.minimumStress)
    (m : MirrorPoint p.X s) : ∃ κ, Sign κ ∧ 0<κ*p.c.k s := by
  obtain ⟨_,_,_,l⟩ := p.least_stress
  have f := d.trans_le (v.trans (l (slowAt p s)))
  rw [Origin.stress,recovered_time,relativeStress,Radius.stress,(mirror_data m).2.2.1] at f
  rcases lt_trichotomy (p.c.k s) 0 with b|b|b
  · exact ⟨-1,.inr rfl,by rw [neg_one_mul];exact neg_pos.mpr b⟩
  · simp [b] at f
  exact ⟨1,.inl rfl,by rw [one_mul];exact b⟩

theorem Resolves.covers {B δ : ℝ} {N M : ℕ} {p : Profile} (b : Resolves B δ N)
    (d : 0<δ) (j : 0<N) (v : LongForm B δ N M p) (k : HasMirror p) :
    ∃ σ a, Sign σ ∧ Axis a ∧ Label σ a N M p := by
  obtain ⟨z,s,u⟩ := (has_mirror (v.counted.nonzero j)).mp k
  have m := (normal_iff p s).mpr ⟨z,u⟩
  obtain ⟨κ,i,y⟩ := mirror_sign d v.stress m
  obtain ⟨σ,h,r⟩ := v.counted.signed
  obtain ⟨q,x,e,t,_,w⟩ := v.representative m i y r
  obtain ⟨a,l,_,f⟩ := b t (sign_product i h) w
  exact ⟨κ*σ,a,sign_product i h,l,q,x,e,t.origin,f⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.mirror_sign
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Resolves.covers
