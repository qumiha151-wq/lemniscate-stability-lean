import SolitonClassification.Mirror.ThreeImages

/-! # The three-image lower bound with short-class uniqueness and unit-turn embeddedness -/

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

theorem embedding {δ : ℝ} (d : 0<δ) :
    ∃ R, ∀ B≥R, ∀ {p : Profile} {N M : ℕ}, Eligible B δ N M p → N=1 → p.Simple := by
  obtain ⟨R,h⟩ := embedded_unit_turn d
  refine ⟨R,fun _ v p N M b i => p.simple_iff_injective.mpr
    (h p (v.trans b.high) ?_ ?_)⟩
  · obtain ⟨_,_,_,u⟩ := p.least_stress
    exact fun x => b.stress.trans (u x)
  have y := b.winding
  rw [i,Nat.cast_one,one_mul] at y
  exact eq_or_eq_neg_of_abs_eq y

theorem three_primitive {δ : ℝ} (d : 0<δ) (e : δ<target^2) :
    ∃ R, ∀ B≥R, ∀ {N : ℕ}, 0<N → ∀ {ε : ℝ}, 0<ε →
      ∀ᶠ M in atTop, Nat.Coprime N M → ∃ p q r : Profile,
        Triple B δ ε N M p q r ∧ (N=1 → p.Simple ∧ q.Simple ∧ r.Simple) ∧
        ∀ u, Eligible B δ N M u → u.TwoRoots → p.H=u.H ∧ Equivalent p u := by
  obtain ⟨S,h⟩ := embedding d
  obtain ⟨T,t⟩ := short_class
  refine ⟨max S T,fun B b N i ε v => ?_⟩
  obtain ⟨s,w⟩ := max_le_iff.mp b
  filter_upwards [three_images i B e v] with M k c
  obtain ⟨p,q,r,f⟩ := k c
  refine ⟨p,q,r,f,fun y => ⟨h B s f.first.toEligible y,h B s f.second.toEligible y,
    h B s f.third.toEligible y⟩,fun u z l => ?_⟩
  exact t _ _ N M (w.trans f.first.high) (w.trans z.high) f.short l f.first.toCounted z.toCounted

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.embedding
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.three_primitive
