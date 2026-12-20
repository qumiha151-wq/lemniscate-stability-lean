import SolitonClassification.Counting.DiagonalStrip

/-! # Every nonzero strip contains exactly one transverse solution in each half cell -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

variable {N k r : ℕ} {t : ℝ}

def Single (N r : ℕ) (H T : ℝ → ℝ → Prop) :=
  ∃ x y, H x y ∧ fitsLabel N r x ∧ T x y ∧
    ∀ u v, H u v → u=x ∧ v=y

theorem fit_neighborhood (p : 0<N) (h : label t=r/(N:ℝ)) :
    ∀ᶠ x in 𝓝 t, fitsLabel N r x := by
  have b : 0<(N:ℝ) := by exact_mod_cast p
  have u := (((label_c.tendsto t).const_mul (N:ℝ)).sub_const (r:ℝ)).abs
  rw [h,mul_div_cancel₀ _ b.ne',sub_self,abs_zero] at u
  exact u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))

namespace Visit
variable (v : Visit N k r)

theorem concentrate (i : 0<k) (e : label t=r/(N:ℝ)) {I : Set ℝ} (h : I∈𝓝 t) :
    ∀ᶠ n in atTop, ∀ x y, v.Hit n x y → x∈I ∧ y∈I := by
  apply v.reduce_hits
  intro φ f x y u w a b l m
  obtain ⟨_,j,g⟩ := (v.sub f).limits i a b l m
  have d := label_strict.injective (j.trans e.symm)
  subst w
  subst u
  exact (l.eventually h).and (m.eventually h)

theorem one (i : 0<k) :
    ∀ᶠ n in atTop, Single N r (v.Hit n) (v.s.transverse v.first v.second n) := by
  have q := v.turns.round_return v.index i v.residue_eq
  obtain ⟨t,a,b,c⟩ := q.crosses v.start v.many (v.turns.interior v.index i v.residue_eq)
  have w := fit_neighborhood v.turns.positive b
  obtain ⟨I,h,u,m⟩ := c _ (inter_mem (Ioo_mem_nhds a.1 a.2) w)
  filter_upwards [v.turns.strip_contains v.index crest,m,v.concentrate i b h] with n y g z
  obtain ⟨⟨x,j,v₁,j₁,p⟩,d⟩ := g
  obtain ⟨r₁,k₁⟩ := d _ j _ j₁ p
  refine ⟨x,v₁,⟨Ioo_subset_Ico_self (u j).1,y (Ioo_subset_Icc_self (u j₁).1),p⟩,
    (u j).2,r₁,?_⟩
  intro t₁ t₂ e
  exact k₁ _ (z _ _ e).1 _ (z _ _ e).2 e.2.2

end Visit

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Visit.one
