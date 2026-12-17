import LengthGrowth.Winding.Angles

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {L C ε : ℝ} {K k : ℝ → ℝ} {X T P : ℝ → ℂ}

structure Approximation (K : ℝ → ℝ) (P : ℝ → ℂ) (C L ε : ℝ) (k : ℝ → ℝ)
    (X T : ℝ → ℂ) : Prop extends Arc L k X T where
  model : RoundEnd K P C
  regular : Continuous k
  end_angle : ∀ z, T z = spin (phase L k z)
  error : ∀ z ∈ Icc (0:ℝ) 1, |k z - K (L*z)| ≤ ε

namespace Approximation
variable (h : Approximation K P C L ε k X T)
include h

theorem error_nn : 0 ≤ ε :=
  (abs_nonneg _).trans (h.error 0 ⟨le_rfl,zero_le_one⟩)

theorem close {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    ‖X z - T z * P (L*z)‖ ≤ L * ε * (C+1) :=
  (frame_bound h.toArc h.model.toBody h.model.bounded h.error hz).trans
    (mul_le_of_le_one_right (mul_nonneg (mul_nonneg h.pos.le h.error_nn)
      (add_nonneg h.model.nonneg zero_le_one)) hz.2)

theorem radial {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    |‖X z‖ - ‖P (L*z)‖| ≤ L * ε * (C+1) := by
  simpa only [norm_mul,h.unit,one_mul] using
    (abs_norm_sub_norm_le _ _).trans (h.close hz)

theorem k_gap {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    |k z - 1| ≤ ε + C * tail (L*z) := by
  exact (abs_sub_le _ (K (L*z)) _).trans (add_le_add (h.error z hz)
    (h.model.curve _ (mul_nonneg h.pos.le hz.1)))

theorem phase_gap {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    |phase L k z - L*(z-1)| ≤ L*ε + 8*C*tail (L*z) := by
  have hc : Continuous (fun x => L*k x) := continuous_const.mul h.regular
  have he : phase L k z - L*(z-1) = ∫ x in z..1, L - L*k x := by
    rw [phase,intervalIntegral.integral_symm,
      intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable z 1),
      intervalIntegral.integral_const,smul_eq_mul]
    ring
  have ht : Continuous (fun x => L * tail (L*x)) :=
    continuous_const.mul (tail_cont.comp (continuous_const.mul continuous_id'))
  rw [he,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hz.2).trans
  apply (intervalIntegral.integral_mono_on hz.2
    ((continuous_const.sub hc).norm.intervalIntegrable _ _)
    ((continuous_const.add (continuous_const.mul ht)).intervalIntegrable _ _)
    (g := fun x => L*ε + C*(L*tail (L*x))) (fun x hx => ?_)).trans
  · rw [intervalIntegral.integral_add intervalIntegrable_const
        ((show Continuous (fun x => C*(L*tail (L*x))) from continuous_const.mul ht).intervalIntegrable z 1),
        intervalIntegral.integral_const_mul C,tail_integral,
        intervalIntegral.integral_const,smul_eq_mul]
    have ha := mul_nonneg hz.1 (mul_nonneg h.pos.le h.error_nn)
    have hb := mul_nonneg h.model.nonneg (tail_pos (L*1)).le
    linarith only [ha,hb]
  · rw [Real.norm_eq_abs,Pi.sub_apply,abs_sub_comm,← mul_sub_one,abs_mul,abs_of_pos h.pos]
    apply (mul_le_mul_of_nonneg_left (h.k_gap ⟨hz.1.trans hx.1,hx.2⟩) h.pos.le).trans
    exact le_of_eq (by ring)

theorem winding {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    ‖X z - circle (L*(z-1))‖ ≤ L*ε*(C+2) + 9*C*tail (L*z) := by
  have b := h.model.tail (L*z) (mul_nonneg h.pos.le hz.1)
  have d : ‖T z - spin (L*(z-1))‖ ≤ L*ε + 8*C*tail (L*z) := by
    rw [h.end_angle]
    exact (spin_lip _ _).trans (h.phase_gap hz)
  have e : X z - circle (L*(z-1)) =
      X z - T z * P (L*z) + T z*(P (L*z)+I) - (T z - spin (L*(z-1))) * I := by
    unfold circle
    ring
  rw [e]
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul,h.unit,one_mul,norm_mul,norm_I,mul_one]
  apply (add_le_add (add_le_add (h.close hz) b) d).trans
  unfold tail
  exact le_of_eq (by ring)

end Approximation

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Approximation.radial
#print axioms LengthGrowth.Winding.Approximation.phase_gap
#print axioms LengthGrowth.Winding.Approximation.winding
