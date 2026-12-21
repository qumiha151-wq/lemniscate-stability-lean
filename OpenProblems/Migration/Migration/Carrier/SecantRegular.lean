import Migration.Carrier.SecantField

/-! # The full chord field of an embedding never vanishes, including both limiting tangents -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {X : ℝ → ℂ} {x y h : ℝ}

variable (p : Embedded X)
include p

theorem secant_eq (x : ℝ) (u : h ∈ Ioo 0 (2*π)) :
    ∃ r : ℝ, 0 < r ∧ r • secant X x h = X (x+h) - X x := by
  rcases le_total h π with q|q
  · exact ⟨h,u.1,by rw [secant,if_pos q,meanT_diff p.reg]⟩
  refine ⟨2*π-h,sub_pos.mpr u.2,?_⟩
  rw [second p _ q,smul_neg,meanT_diff p.reg,show x+h+(2*π-h) = x+2*π by ring,p.per,neg_sub]

theorem secant_ne (x : ℝ) (u : h ∈ cell) : secant X x h ≠ 0 := by
  rcases u.1.eq_or_lt with e|l
  · rw [← e,secant_zero]; exact p.regular x
  rcases u.2.eq_or_lt with e|r
  · rw [e,secant_end p]; exact neg_ne_zero.mpr (p.regular x)
  obtain ⟨v,_,d⟩ := secant_eq p x ⟨l,r⟩
  intro e
  rw [e,smul_zero] at d
  have k := p.simple x (left_mem_Ico.mpr (lt_add_of_pos_right x period_pos))
    (show x+h ∈ Ico x (x+2*π) from ⟨le_add_of_nonneg_right l.le,add_lt_add_right r x⟩)
    (sub_eq_zero.mp d.symm).symm
  exact (lt_add_of_pos_right x l).ne k

theorem supporting_point : ∃ x, ∀ y, (X x).re ≤ (X y).re := by
  obtain ⟨z,_,r⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr period_pos.le) (Complex.continuous_re.comp p.reg.continuous).continuousOn
  refine ⟨z,fun y => ?_⟩
  obtain ⟨q,d,e⟩ := p.per.exists_mem_Ico period_pos y 0
  rw [zero_add] at d
  rw [e]
  exact r (Ico_subset_Icc_self d)

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.secant_eq
#print axioms MigrationGeometry.Carrier.Degree.secant_ne
#print axioms MigrationGeometry.Carrier.Degree.supporting_point
