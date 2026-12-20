import SolitonClassification.Mirror.MarkArrangement

/-! # Exactly three mirror-symmetric primitive shapes for all large coprime counts -/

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

structure Classified (B δ ε : ℝ) (N M : ℕ) (p q r : Profile) : Prop extends Triple B δ ε N M p q r where
  covers : Exhaustive B δ N M p q r
  marks : Arrangement ε M q r
  unit : N=1 → p.Simple ∧ q.Simple ∧ r.Simple

theorem mirror_classification {δ : ℝ} (d : 0<δ) (e : δ<target^2) {N : ℕ} (j : 0<N) :
    ∃ R, ∀ B≥R, ∀ {ε : ℝ}, 0<ε → ∀ᶠ M in atTop, Nat.Coprime N M →
      ∃ p q r, Classified B δ ε N M p q r := by
  obtain ⟨S,s⟩ := label_threshold d j
  obtain ⟨T,t⟩ := short_class
  obtain ⟨L,l⟩ := embedding d
  refine ⟨max S (max T L),?_⟩
  intro B w ε i
  simp only [max_le_iff] at w
  let η := min ε margin
  have y : 0<η := lt_min i margin_pos
  have k : η≤margin := min_le_right _ _
  have z : η≤ε := min_le_left _ _
  filter_upwards [short_member j B (e.trans target_sq) y,two_shapes j B e y k] with M a b c
  obtain ⟨p,f,o,m⟩ := a c
  obtain ⟨_,_,v,u,h⟩ := b c
  have g := v.marks.stress
  have x := u.marks.stress
  have r : Triple B δ ε N M p v.wind.actual u.wind.actual :=
    ⟨f,v.member,u.member,o,⟨v.support.2.1,u.support.2.1⟩,
      ⟨m.trans_le z,g.trans_le z,x.trans_le z⟩,separate_levels k m g,separate_levels k m x,h⟩
  refine ⟨_,_,_,r,?_,mark_arrangement v u z,fun i => ⟨l B w.2.2 f.toEligible i,
    l B w.2.2 v.member.toEligible i,l B w.2.2 u.member.toEligible i⟩⟩
  intro q a
  by_cases r : q.TwoRoots
  · exact .inl (t p q N M (w.2.1.trans f.high) (w.2.1.trans a.high)
      o r f.toCounted a.toCounted).2
  exact .inr (exhaust_long v u (s B w.1) d k ⟨a.high,a.stress,a.toCounted,r⟩ a.mirror)

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.mirror_classification
