import SolitonClassification.Limits.CircuitPeriod

/-! # An integral number of phase turns on every support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

open Radius
namespace Circuit
variable (p : Circuit)

theorem repeat_phase {u : ℝ} (j : p.SupportLap u) (a : p.slow.Chart) (x t : ℝ) :
    a.time.symm (t+u)-a.time.symm t=a.time.symm (x+u)-a.time.symm x := by
  let f (t : ℝ) := a.time.symm (t+u)-a.time.symm t
  have d (t : ℝ) : HasDerivAt f 0 t := by
    apply (((a.derivative _).comp t ((hasDerivAt_id' t).add_const u)).sub (a.derivative t)).congr_deriv
    rw [p.speed_period j t,mul_one,sub_self]
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) t x

theorem cycle_number {u : ℝ} (j : p.SupportLap u) (a : p.slow.Chart) :
    ∃ k : ℕ, 1≤k ∧ ∀ x, a.time.symm (x+u)=a.time.symm x+k*p.slow.step := by
  let t := a.time (-crest/p.slow.rate)
  have i : p.slow.phaseAt (a.time.symm t)=0 := by
    unfold t
    rw [a.time.symm_apply_apply,Motion.phaseAt,mul_div_cancel₀ _ p.slow.rate_pos.ne',neg_add_cancel]
  have k (x : ℝ) := a.velocity (a.time.symm x)
  simp only [a.time.apply_symm_apply] at k
  have b : V (p.slow.phaseAt (a.time.symm (t+u)))=1 := by
    rw [←k,p.v_period j t,k,i,V_at_start]
  have d : 0<p.slow.phaseAt (a.time.symm (t+u)) := i ▸
    (add_lt_add_left (mul_lt_mul_of_pos_left
      (a.time.symm.strictMono (lt_add_of_pos_right t j.positive)) p.slow.rate_pos) crest)
  obtain ⟨n,g,r⟩ := V_return b d
  refine ⟨n,g,fun x => ?_⟩
  rw [←sub_eq_iff_eq_add',p.repeat_phase j a t x,Motion.step,←mul_div_assoc,
    eq_div_iff p.slow.rate_pos.ne']
  unfold Motion.phaseAt at r i
  linarith

end Circuit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Circuit.cycle_number
