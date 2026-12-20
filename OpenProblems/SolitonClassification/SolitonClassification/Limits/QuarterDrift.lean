import SolitonClassification.Limits.CubicDrift

/-! # The exact drift integrals and the simple zero of the reflected shooting equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem real_half (t θ : ℝ) : (∫ z in θ..θ+π, realPart t z)=0 := by
  simp_rw [real_poly]
  exact Quartic.sine_half _ θ

theorem imag_half {t : ℝ} (i : 0<t) (θ : ℝ) :
    (∫ z in θ..θ+π, imagPart t z)=π*amplitude t*Q (ellipseVariable t) := by
  simp_rw [imag_poly]
  rw [Quartic.half,value i,mul_assoc]

theorem imag_quarter {t : ℝ} (i : 0<t) :
    (∫ z in (0:ℝ)..π/2, imagPart t z)=π*amplitude t*Q (ellipseVariable t)/2 := by
  simp_rw [imag_poly]
  rw [Quartic.quarter,value i];ring

def defect (t : ℝ) := (∫ z in (0:ℝ)..π/2, imagPart t z)/(omega0*t)

theorem defect_eq {t : ℝ} (i : 0<t) :
    defect t=π*amplitude t/(2*omega0*t)*Q (ellipseVariable t) := by
  rw [defect,imag_quarter i];ring

theorem amp_pos {t : ℝ} (u : t∈Ioo (0:ℝ) 1) : 0<amplitude t :=
  div_pos (mul_pos D_pos (sub_pos.mpr (pow_lt_one₀ u.1.le u.2 (by decide))))
    (mul_pos two_pos u.1)

theorem vanishing_iff {t : ℝ} (i : t∈Ioo (0:ℝ) 1) : defect t=0 ↔ t=target := by
  have j := amp_pos i
  have k := omega0_pos
  have t0 := i.1
  rw [defect_eq t0,mul_eq_zero,or_iff_right (by positivity)]
  exact ⟨fun v => selected.unique ⟨i,v⟩ ⟨target_bounds,target_eq⟩,fun e => e.symm ▸ target_eq⟩

theorem defect_simple : deriv defect target<0 := by
  have i := target_bounds.1
  have k := omega0_pos
  have j := amp_pos target_bounds
  let f (t : ℝ) := π*amplitude t/(2*omega0*t)
  have w : DifferentiableAt ℝ f target := by
    unfold f amplitude
    fun_prop (disch:=positivity)
  have e : defect=ᶠ[𝓝 target] fun t => f t*Q (ellipseVariable t) :=
    (lt_mem_nhds i).mono fun _ h => defect_eq h
  rw [e.deriv_eq]
  change deriv (f * fun t => Q (ellipseVariable t)) target<0
  rw [(w.hasDerivAt.mul (Q_at_d i)).deriv]
  rw [target_eq,mul_zero,zero_add]
  exact mul_neg_of_pos_of_neg (show 0<f target by unfold f;positivity)
    (mul_neg_of_pos_of_neg slope_pos (rate_negative target_bounds))

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.real_half
#print axioms ClosedSimilarity.Limits.Selected.imag_half
#print axioms ClosedSimilarity.Limits.Selected.imag_quarter
#print axioms ClosedSimilarity.Limits.Selected.vanishing_iff
#print axioms ClosedSimilarity.Limits.Selected.defect_simple
