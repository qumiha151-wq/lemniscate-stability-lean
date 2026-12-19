import SolitonClassification.Limits.ReversibleGraph

/-! # Compute the two oscillator averages by periodic antiderivatives -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem avg_derivative {f : Wave} {g : ℝ → ℝ} {c : ℝ} (p : Function.Periodic g cycle)
    (h : ∀ x, HasDerivAt g (atPhase f x-c) x) : avg f=c := by
  have j : (∫ t in (0:ℝ)..cycle, atPhase f t-c)=g cycle-g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      (((at_c f).sub continuous_const).intervalIntegrable _ _)
  have i := p 0
  rw [zero_add] at i
  rw [i,sub_self,intervalIntegral.integral_sub ((at_c f).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    sub_eq_zero] at j
  rw [avg_eq,j,mul_div_cancel_left₀ _ cycle_pos.ne']

theorem m_two : avg (mW^2)=γ := by
  apply avg_derivative (g:=fun t => excess (t+crest))
    (fun t => by dsimp;rw [add_right_comm,excess_p _])
  intro t
  change HasDerivAt _ (atPhase mW t^2-γ) t
  rw [at_m]
  simpa only [mul_one,Function.comp_def] using
    ((excess_d (t+crest)).comp t ((hasDerivAt_id' t).add_const crest))

theorem m_four : avg (mW^4)=1/3 := by
  apply avg_derivative (g:=fun t => -(M (t+crest)*V (t+crest)/3))
    (fun t => by dsimp;rw [add_right_comm,M_p _,V_p _])
  intro t
  change HasDerivAt _ (atPhase mW t^4-1/3) t
  rw [at_m]
  have e := (hasDerivAt_id' t).add_const crest
  apply (((((M_d _).comp t e).mul ((V_d _).comp t e)).div_const 3).neg).congr_deriv
  simp only [Function.comp_def]
  linear_combination -1/3*oval (t+crest)

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.m_two
#print axioms ClosedSimilarity.Limits.Branch.m_four
