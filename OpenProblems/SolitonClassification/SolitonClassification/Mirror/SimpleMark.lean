import SolitonClassification.Mirror.ReciprocalMark

/-! # The averaged last coordinate has a simple zero for every marking -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def shift (σ : ℝ) (n : ℕ) (t : ℝ) := σ*(n*defect t)

variable {a σ : ℝ} {n : ℕ} (i : Axis a)
include i

theorem Axis.zero : defect a=0 := by rw [defect_eq i.1,i.2.2,mul_zero]

theorem Axis.amp : amplitude a≠0 := by
  have h := i.1
  have w : a^2≠1 := fun e => i.2.1 ((sq_eq_sq₀ h.le zero_le_one).mp (by rw [e,one_pow]))
  rw [amplitude]
  exact div_ne_zero (mul_ne_zero D_pos.ne' (sub_ne_zero.mpr w.symm)) (by positivity)

theorem Axis.rate : variableRate a≠0 := by
  have h := i.1
  have w : a^4≠1 := by
    rcases lt_or_gt_of_ne i.2.1 with l|l
    · exact (pow_lt_one₀ h.le l (by decide)).ne
    exact (one_lt_pow₀ l (by decide)).ne'
  exact div_ne_zero (sub_ne_zero.mpr w) (by positivity)

theorem Axis.defect_deriv : deriv defect a≠0 := by
  have p := i.1
  have w := omega0_pos
  let f (t : ℝ) := π*amplitude t/(2*omega0*t)
  have y : DifferentiableAt ℝ f a := by unfold f amplitude;fun_prop (disch:=positivity)
  have e : defect=ᶠ[𝓝 a] fun t => f t*Q (ellipseVariable t) :=
    (lt_mem_nhds p).mono fun _ h => defect_eq h
  rw [e.deriv_eq]
  change deriv (f * fun x => Q (ellipseVariable x)) a≠0
  rw [(y.hasDerivAt.mul (Q_at_d p)).deriv,i.2.2,mul_zero,zero_add]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero pi_pos.ne' i.amp) (by positivity))
    (mul_ne_zero slope_pos.ne' i.rate)

theorem shift_zero (σ : ℝ) (n : ℕ) : shift σ n a=0 := by rw [shift,i.zero,mul_zero,mul_zero]

theorem shift_simple (h : Sign σ) (b : 0<n) : deriv (shift σ n) a≠0 := by
  unfold shift
  rw [deriv_const_mul_field,deriv_const_mul_field]
  exact mul_ne_zero h.ne (mul_ne_zero (by positivity) i.defect_deriv)

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.shift_simple
