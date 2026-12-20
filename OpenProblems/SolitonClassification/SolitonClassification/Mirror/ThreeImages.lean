import SolitonClassification.Mirror.MirrorClass

/-! # Three pairwise nonsimilar primitive mirrored images for every large coprime count -/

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

open ShapeMoments.Shooting

def Equivalent (p q : Profile) := Related (range p.X) (range q.X)

structure Triple (B δ ε : ℝ) (N M : ℕ) (p q r : Profile) : Prop where
  first : Member B δ N M M p
  second : Member B δ N M (copies M) q
  third : Member B δ N M (copies M) r
  short : p.TwoRoots
  nonshort : ¬q.TwoRoots ∧ ¬r.TwoRoots
  close : |p.minimumStress-1|<ε ∧ |q.minimumStress-target^2|<ε ∧ |r.minimumStress-target^2|<ε
  distinct : ¬Equivalent p q ∧ ¬Equivalent p r ∧ ¬Equivalent q r

theorem separate_levels {p q : Profile} {ε : ℝ} (i : ε≤margin)
    (v : |p.minimumStress-1|<ε) (w : |q.minimumStress-target^2|<ε) : ¬Equivalent p q := by
  apply Images.distinct
  rw [margin] at i
  linarith [(abs_lt.mp v).1,(abs_lt.mp w).2,target_sq]

theorem three_images {N : ℕ} (i : 0<N) (B : ℝ) {δ ε : ℝ} (d : δ<target^2) (u : 0<ε) :
    ∀ᶠ M in atTop, Nat.Coprime N M → ∃ p q r, Triple B δ ε N M p q r := by
  let η := min ε margin
  have e : 0<η := lt_min u margin_pos
  have k : η≤margin := min_le_right _ _
  have v : η≤ε := min_le_left _ _
  filter_upwards [short_member i B (d.trans target_sq) e,two_shapes i B d e k] with M a b h
  obtain ⟨p,s,z,y⟩ := a h
  obtain ⟨_,_,f,g,x⟩ := b h
  have r := f.marks.stress
  have t := g.marks.stress
  exact ⟨_,_,_,s,f.member,g.member,z,⟨f.support.2.1,g.support.2.1⟩,
    ⟨y.trans_le v,r.trans_le v,t.trans_le v⟩,separate_levels k y r,separate_levels k y t,x⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.three_images
