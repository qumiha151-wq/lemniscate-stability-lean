import LengthGrowth.Winding.PhaseAtInfinity

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {L C ε : ℝ} {K k : ℝ → ℝ} {X T P : ℝ → ℂ}

/-- Uniform approximation on the whole growing arc, including the
transition. The angular phase is minus the rescaled length. -/
def tolerance (C L ε : ℝ) := (C+1)*(2*(L*ε)+8*C*tail L)

namespace Approximation
variable (h : Approximation K P C L ε k X T)
include h

theorem phase_error (hc : Continuous K) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    |phase L k z - (-L + theta K (L*z))| ≤ L*ε + 8*C*tail L := by
  let d (u : ℝ) := phase L k u - (-L + theta K (L*u))
  have hd (u : ℝ) : HasDerivAt d (L*(k u-K (L*u))) u := by
    have cg : Continuous (fun x => L * k x) := continuous_const.mul h.regular
    have df : HasDerivAt (phase L k) (L*k u) u :=
      intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 1 u)
        cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
    have dt := (theta_d hc (L*u)).comp u ((hasDerivAt_id' u).const_mul L)
    apply (df.sub (dt.const_add (-L))).congr_deriv
    ring
  have v := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt)
    (C := L*ε) (fun x hx => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos h.pos]
      exact mul_le_mul_of_nonneg_left (h.error x hx) h.pos.le) ⟨zero_le_one,le_rfl⟩ hz
  have v' : |d z - d 1| ≤ L*ε := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at v
    exact v.trans (mul_le_of_le_one_right (mul_nonneg h.pos.le h.error_nn)
      (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩))
  have e : |d 1| ≤ 8*C*tail L := by
    have e₀ : phase L k 1 = 0 := by simp [phase]
    unfold d
    rw [e₀,mul_one,zero_sub,abs_neg,neg_add_eq_sub]
    exact h.model.theta_gap hc h.pos.le
  change |d z| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp v',abs_le.mp e]

theorem rotation (hc : Continuous K) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    ‖X z - profile K P (-L) (L*z)‖ ≤ tolerance C L ε := by
  have v : ‖T z - spin (-L+theta K (L*z))‖ ≤ L*ε + 8*C*tail L := by
    rw [h.end_angle]
    exact (spin_lip _ _).trans (h.phase_error hc hz)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (T z * P (L*z)) _).trans
  rw [profile,← sub_mul,norm_mul]
  apply (add_le_add (h.close hz) (mul_le_mul v (h.model.bounded _
    (mul_nonneg h.pos.le hz.1)) (norm_nonneg _) ((norm_nonneg _).trans v))).trans
  exact le_of_eq (by unfold tolerance; ring)

end Approximation

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Approximation.phase_error
#print axioms LengthGrowth.Winding.Approximation.rotation
