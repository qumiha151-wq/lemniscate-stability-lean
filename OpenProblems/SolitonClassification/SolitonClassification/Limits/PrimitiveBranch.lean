import SolitonClassification.Limits.CountBranch

/-! # Every positive period of curvature is a whole number of fast cycles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

theorem k_period_v {a : ℝ} (p : Function.Periodic r.k a) : Function.Periodic r.v a := by
  intro x
  have d := (r.k_d (x+a)).comp x ((hasDerivAt_id' x).add_const a)
  have e : (r.k ∘ fun y => y+a)=r.k := funext p
  rw [e,mul_one] at d
  exact d.unique (r.k_d _)

theorem crest_velocity (s : ℝ) :
    V (r.phaseAt s+crest)=1 ↔ r.k s=0 ∧ 0<r.v s := by
  rw [r.zero_iff,v,Function.comp_apply,slope]
  have a := oval (r.phaseAt s+crest)
  constructor
  · intro e
    rw [e] at a ⊢
    exact ⟨by apply eq_zero_of_pow_eq_zero (n:=4);linarith,
      div_pos (mul_pos (sq_pos_of_pos r.pos) one_pos) (sq_pos_of_pos (r.up _))⟩
  rintro ⟨e,b⟩
  rw [lt_div_iff₀ (sq_pos_of_pos (r.up _)),zero_mul] at b
  have m := pos_of_mul_pos_right b (sq_nonneg _)
  rw [e] at a
  nlinarith

theorem primitive {a : ℝ} (b : 0<a) (p : Function.Periodic r.k a) :
    ∃ n : ℕ, 1≤n ∧ a=n*r.length := by
  let x := r.clock (-crest)
  have e : r.phaseAt x+crest=0 := by
    rw [phaseAt,show x=r.clock (-crest) from rfl,r.clock.symm_apply_apply,neg_add_cancel]
  have j : V (r.phaseAt (x+a)+crest)=1 := by
    rw [r.crest_velocity,p _,r.k_period_v p _,←r.crest_velocity,e,V_at_start]
  have i := r.phaseAt.strictMono (lt_add_of_pos_right x b)
  obtain ⟨n,l,d⟩ := V_return j (by linarith)
  refine ⟨n,l,?_⟩
  apply add_left_cancel (a:=x)
  apply r.phaseAt.injective
  rw [repeat_angle r.phase_step n]
  linarith

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.primitive
