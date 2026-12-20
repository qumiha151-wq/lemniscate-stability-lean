import SolitonClassification.Reflection.PositiveArclength

/-! # Reflection and translation in physical arclength -/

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

namespace Journey
variable (p : Journey)

theorem speed_even (s : ℝ) : p.speed (-s)=p.speed s := by
  have b (t : ℝ) (i : t∈Icc (0:ℝ) 1) : p.speed (-t)=p.speed t := by
    change moving p.z p.j p.H (-t)*(p.R*√((reflected p.z p.j).w (-t)))=_
    rw [p.hits.moving_even t i,Hits.w_even _ _ t i];rfl
  obtain ⟨n,k,_⟩ := existsUnique_add_zsmul_mem_Ico (show (0:ℝ)<2 by norm_num) s (-1)
  let x := s+n • (2:ℝ)
  have j : -1≤x := k.1
  have l : x< -1+2 := k.2
  have e : p.speed (-x)=p.speed x := by
    rcases le_total 0 x with i|i
    · exact b x ⟨i,by linarith⟩
    simpa only [neg_neg] using (b (-x) ⟨by linarith,by linarith⟩).symm
  simp only [x,neg_add,←neg_zsmul,p.speed_p.zsmul _ _] at e
  exact e

theorem clock_step (s : ℝ) : p.clock (s+2)=p.clock s+p.length := by
  let g (t : ℝ) := p.clock (t+2)-p.clock t
  have v (t : ℝ) : HasDerivAt g 0 t := by
    apply (((p.clock_d _).comp t ((hasDerivAt_id' t).add_const 2)).sub (p.clock_d t)).congr_deriv
    rw [p.speed_p t,mul_one,sub_self]
  have w := is_const_of_deriv_eq_zero (fun x => (v x).differentiableAt) (fun x => (v x).deriv) s 0
  simp only [g,zero_add,p.clock_zero,sub_zero] at w
  rw [length];linarith

theorem clock_neg (s : ℝ) : p.clock (-s)= -p.clock s := by
  let g (t : ℝ) := p.clock (-t)+p.clock t
  have v (t : ℝ) : HasDerivAt g 0 t := by
    apply (((p.clock_d _).comp t (hasDerivAt_id' t).neg).add (p.clock_d t)).congr_deriv
    rw [Pi.neg_apply,p.speed_even];ring
  have w := is_const_of_deriv_eq_zero (fun x => (v x).differentiableAt) (fun x => (v x).deriv) s 0
  simp only [g,neg_zero,p.clock_zero] at w
  linarith

theorem clock_one : p.clock 1=p.length/2 := by
  have k := p.clock_step (-1)
  rw [p.clock_neg,show (-1:ℝ)+2=1 by norm_num] at k
  linarith

theorem parameter_step (s : ℝ) : p.parameter (s+p.length)=p.parameter s+2 := by
  apply p.clock.injective
  rw [p.clock_step,parameter,p.clock.apply_symm_apply,p.clock.apply_symm_apply]

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.clock_one
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.parameter_step
