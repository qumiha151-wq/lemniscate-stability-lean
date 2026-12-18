import SolitonClassification.Families.Minimum

/-! # Recognizing the minimal representative -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
def checkPoint (i : Direction) := {z : Signature × ℝ |
  z.2∈Icc (0:ℝ) 1 ∧ overtakes i z.1 (z.2*z.1 0)}

theorem check_tame (i : Direction) : Tame (checkPoint i) := by
  have a : Tame {z : Signature × ℝ | 0≤z.2} := Tame.le contDiff_const contDiff_snd
  have b : Tame {z : Signature × ℝ | z.2≤1} := Tame.le contDiff_snd contDiff_const
  exact (a.inter b).inter (overtakes_scaled i)

theorem match_moving (i : Direction) {p : Signature} (hp : p∈moving) :
    matchSign i p ↔ ∃ t,(p,t)∈checkPoint i ∧ critical (p,t)=0 := by
  have l := hp.1.1
  constructor
  · rintro ⟨s,⟨⟨⟨a,b⟩,z⟩,_⟩,h⟩
    refine ⟨s/p 0,⟨⟨div_nonneg a l.le,(div_le_one l).mpr b⟩,?_⟩,?_⟩
    · simpa only [div_mul_cancel₀ _ l.ne'] using h
    · simpa only [critical,div_mul_cancel₀ _ l.ne'] using z
  · rintro ⟨t,⟨ht,r⟩,z⟩
    exact ⟨t*p 0,⟨⟨⟨mul_nonneg ht.1 l.le,mul_le_of_le_one_left l.le ht.2⟩,z⟩,
      fun j => (hp.2 j).elim⟩,r⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
theorem one_comparison (i : Direction) :
    Tame {p | Canonical p ∧ matchSign i p} := by
  have u : Tame moving := return_tame.inter (Tame.opened moving_open)
  have b := tame_hit (check_tame i) critical_an u nonflat
  convert canonical_tame.inter ((fixed_tame.inter (overtakes_zero i)).union b) using 1
  ext p
  change (Canonical p ∧ matchSign i p) ↔ Canonical p ∧
    ((equilibrium p ∧ overtakes i p 0) ∨
      p∈moving ∧ ∃ t,(p,t)∈checkPoint i ∧ critical (p,t)=0)
  refine and_congr_right fun h => ?_
  by_cases k : equilibrium p
  · have j : p∉moving := fun a => a.2 k
    simp only [k,j,match_fixed i h k,true_and,false_and,or_false]
  · have j : p∈moving := ⟨⟨h.1,h.2.1⟩,k⟩
    simp only [k,j,match_moving i j,true_and,false_and,false_or]

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
def portraits := {p | prime p ∧ ImageDomain (Shooting.cut p)}

theorem portraits_tame : Tame portraits := by
  have e := Tame.conjunction (p:=fun i p => Canonical p ∧ matchSign i p)
    (finite_univ : (univ : Set Direction).Finite) one_comparison
  convert prime_tame.inter e using 1
  ext p
  change (prime p ∧ ImageDomain (Shooting.cut p)) ↔
    prime p ∧ ∀ i∈(univ : Set Direction),Canonical p ∧ matchSign i p
  refine and_congr_right fun h => ?_
  have a := prime_canonical h
  change ImageCode _ _ ↔ _
  rw [←minimum_iff a,minimum_test a]
  simp only [a,true_and,mem_univ,forall_true_left]

theorem picture_catalogue : Nonempty (Catalogue 4 portraits) :=
  catalogue_of_subset portraits_tame (fun _ h => prime_canonical h.1)

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.check_tame
#print axioms ClosedSimilarity.Families.match_moving
#print axioms ClosedSimilarity.Families.one_comparison
#print axioms ClosedSimilarity.Families.portraits_tame
#print axioms ClosedSimilarity.Families.picture_catalogue
