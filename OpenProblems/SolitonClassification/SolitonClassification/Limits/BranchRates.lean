import SolitonClassification.Limits.MeasuredCycle

/-! # Quantitative short-period laws for each orientation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Family
variable {q : ℝ} (f : Family q)

theorem quantitative :
    ∃ R C : ℝ, 0<C ∧ ∀ p : Profile, R≤p.H → f.Models p →
      ∀ v, TwoLap p v → Rates p v C := by
  obtain ⟨K,u,b⟩ := f.bounded
  obtain ⟨R,j⟩ := f.transfer b
  refine ⟨R,K*(4*√2),by positivity,fun p h i v k => ?_⟩
  obtain ⟨e,_,w,z,d⟩ := j _ h i _ k.returns
  have o : f.param (p.totalTurn v)=e := d ▸ z.2.2
  obtain ⟨_,_,g,y,a⟩ := f.identifies i k.returns
  subst e
  obtain ⟨x,t,m,_⟩ := f.errors w y a (k.runs g)
  have l : K*f.param (p.totalTurn v)≤K*(4*√2)/p.H := by
    rw [le_div_iff₀ p.Hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left a.parameter_bound u.le
  refine ⟨x.trans l,?_,m.trans l⟩
  rw [←turn_value f.root,←abs_of_pos p.Hp,←abs_mul]
  rw [abs_of_pos p.Hp]
  apply le_trans _ (t.trans l)
  rw [abs_sub_le_iff]
  exact ⟨abs_sub_abs_le_abs_sub _ _,(abs_sub_abs_le_abs_sub _ _).trans_eq (abs_sub_comm _ _)⟩

end Family

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Family.quantitative
