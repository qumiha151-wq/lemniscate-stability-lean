import SolitonClassification.Limits.BranchTurning

/-! # The physical stress is the reciprocal square of the third component times the section stress -/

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

theorem stress_eq {n : ℕ} (i : 0<n) (j : spin (n*r.turn)=1) (s : ℝ) :
    Radius.stress (r.closed i j) s=r.A^2/u r.z (r.phaseAt s)^2 := by
  change √((r.k s^2/2)^2+r.v s^2)=_
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),k,v,Function.comp_apply,Function.comp_apply,curvature,slope]
  have b := r.up (r.phaseAt s)
  have a := r.pos
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  field_simp
  linear_combination oval (r.phaseAt s+crest)

theorem section_stress {n : ℕ} (i : 0<n) (j : spin (n*r.turn)=1) :
    Radius.stress (r.closed i j) 0=r.A^2 := by
  rw [r.stress_eq,r.phase_zero,r.regular.data.2.2,one_pow,div_one]

theorem max_exists {n : ℕ} (i : 0<n) (j : spin (n*r.turn)=1) :
    ∃ x, ∀ t, Radius.stress (r.closed i j) t≤Radius.stress (r.closed i j) x := by
  have c : Continuous r.v := continuous_iff_continuousAt.mpr fun s => (r.v_d s).continuousAt
  apply Pitch.peak _ _ r.length_pos
  · exact ((((r.k_c.pow 2).div_const _).pow 2).add (c.pow 2)).sqrt
  intro t
  change √((r.k _^2/2)^2+r.v _^2)=√((r.k _^2/2)^2+r.v _^2)
  rw [r.k_step _,r.v_step _]

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.stress_eq
#print axioms ClosedSimilarity.Limits.Branch.ArcData.section_stress
#print axioms ClosedSimilarity.Limits.Branch.ArcData.max_exists
