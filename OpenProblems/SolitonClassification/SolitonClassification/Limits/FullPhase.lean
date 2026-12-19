import SolitonClassification.Limits.SupportSpeed
import SolitonClassification.Limits.HalfWave

/-! # Support periods consist of an integer number of phase cycles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open BernoulliGeometry

theorem V_at_start : V 0=1 := by
  rw [V,show angle 0=0 by simp]
  norm_num [BernoulliGeometry.slope]

theorem V_return {s : ℝ} (i : V s=1) (p : 0<s) :
    ∃ j : ℕ, 1≤j ∧ s=j*cycle := by
  rw [V,BernoulliGeometry.slope,div_eq_one_iff_eq (by norm_num),
    div_eq_iff (by positivity)] at i
  have k : cos (angle s)=1 := by nlinarith [sq_nonneg (cos (angle s)-1)]
  obtain ⟨n,m⟩ := (cos_eq_one_iff _).mp k
  have h : s=n*cycle := by
    rw [←arc_angle s,←m,←mul_assoc,←show ((n*2:ℤ):ℝ)=(n:ℝ)*2 by push_cast;rfl,arc_multiple]
    push_cast;ring
  obtain hw := cycle_pos
  rw [h] at p
  have g : 0<n := by exact_mod_cast (pos_of_mul_pos_left p hw.le)
  exact ⟨n.toNat,by omega,by rw [←Int.cast_natCast,Int.toNat_of_nonneg g.le,h]⟩

namespace Profile
variable (p : Profile)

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

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.cycle_number
