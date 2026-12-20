import SolitonClassification.Reflection.MeasuredStress

/-! # Exclusion of every support lap with only two inflections -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

theorem FirstReturn.nonshort {p : Profile} {j m n : ℕ} (r : FirstReturn p j m n)
    (v : 1<j) : ¬p.TwoRoots := by
  obtain ⟨L,h,k,d,e⟩ := r.support
  obtain ⟨u,_,y,g,_⟩ := r.least
  have dn : (n:ℝ)≠0 := (show (0:ℝ)<n by exact_mod_cast d.2.1).ne'
  rw [y] at k
  have f := mul_left_cancel₀ p.Ap.ne' (mul_left_cancel₀ dn k)
  subst u
  rintro ⟨a,t,b⟩
  have l : p.zerosOn 0 L (crossings p.c.k) ⊆ p.zerosOn 0 a (crossings p.c.k) :=
    inter_subset_inter_left _ (Ico_subset_Ico_right (p.arcAt_strict.monotone (g a t)))
  have w := Set.ncard_le_ncard l (Set.finite_of_ncard_ne_zero (by omega))
  omega

theorem Sequence.realizations {a : ℝ} {P : ℕ → Journey} (s : Sequence a P)
    (B : ℝ) {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j in atTop, ∀ {m n : ℕ} (h : RationalTurn (P j).turn m n),
      B<((P j).realize h).H ∧ FirstReturn ((P j).realize h) j m n ∧
      ¬((P j).realize h).TwoRoots ∧ |((P j).realize h).minimumStress-a^2|<ε := by
  filter_upwards [s.high B,s.first,s.measured_limit i,eventually_gt_atTop 1]
    with j v k d l m n h
  exact ⟨(v h).1,k h,(k h).nonshort l,d h⟩

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.FirstReturn.nonshort
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Sequence.realizations
