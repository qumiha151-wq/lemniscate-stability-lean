import LengthGrowth.Winding.Mean

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {L C ε : ℝ} {K k : ℝ → ℝ} {X T P : ℝ → ℂ}

theorem Test.partial_turn {f : ℂ → ℝ} (h : Test f) (hp : 0 < L) :
    L * |(∫ z in (0:ℝ)..1, f (circle (L*(z-1)))) - uniform f| ≤ 4*Real.pi := by
  let g (s : ℝ) := f (circle s) - uniform f
  have hc : Continuous (fun z : ℝ => f (circle (L*(z-1)))) :=
    h.cont.comp (circle_cont.comp (continuous_const.mul (continuous_id'.sub continuous_const)))
  have e : (∫ z in (0:ℝ)..1, f (circle (L*(z-1)))) - uniform f =
      ∫ z in (0:ℝ)..1, g (L*(z-1)) := by
    unfold g
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul]
  rw [e, intervalIntegral.integral_comp_sub_right (fun z => g (L*z)) 1,
    intervalIntegral.integral_comp_mul_left g hp.ne',sub_self,mul_zero,smul_eq_mul,
    abs_mul,abs_inv,abs_of_pos hp,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  exact h.arc _

theorem Arc.cont (a : Arc L k X T) : Continuous X :=
  continuous_iff_continuousAt.mpr fun x => (a.dx x).continuousAt

theorem weighted_tail (L : ℝ) : L * (∫ z in (0:ℝ)..1, tail (L*z)) ≤ 8 := by
  rw [← intervalIntegral.integral_const_mul, tail_integral, mul_zero, mul_one]
  have e : tail 0 = 1 := by simp [tail]
  linarith [tail_pos L]

namespace Approximation
variable (h : Approximation K P C L ε k X T)
include h

theorem compare {f : ℂ → ℝ} (hf : Test f) :
    L * |(∫ z in (0:ℝ)..1, f (X z)) - (∫ z in (0:ℝ)..1, f (circle (L*(z-1))))| ≤
    L^2*ε*(C+2) + 72*C := by
  have hc : Continuous (fun z => f (X z)) := hf.cont.comp h.toArc.cont
  have hd : Continuous (fun z : ℝ => f (circle (L*(z-1)))) :=
    hf.cont.comp (circle_cont.comp (continuous_const.mul (continuous_id'.sub continuous_const)))
  have ht : Continuous (fun u => 9*C*tail (L*u)) :=
    continuous_const.mul (tail_cont.comp (continuous_const.mul continuous_id'))
  rw [← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left _ h.pos.le).trans (b := L *
    ∫ u in (0:ℝ)..1, L*ε*(C+2) + 9*C*tail (L*u))
  · rw [intervalIntegral.integral_add intervalIntegrable_const (ht.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul (9*C), intervalIntegral.integral_const,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (weighted_tail L) h.model.nonneg]
  · apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hc.sub hd).norm.intervalIntegrable _ _) ((continuous_const.add ht).intervalIntegrable _ _)
    intro z hz
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact (hf _ _).trans (h.winding hz)

theorem average {f : ℂ → ℝ} (hf : Test f) :
    L * |(∫ z in (0:ℝ)..1, f (X z)) - uniform f| ≤
      L^2*ε*(C+2) + 72*C + 4*Real.pi := by
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (∫ z in (0:ℝ)..1,
    f (circle (L*(z-1)))) _) h.pos.le).trans
  rw [mul_add]
  exact add_le_add (h.compare hf) (hf.partial_turn h.pos)

end Approximation

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Test.partial_turn
#print axioms LengthGrowth.Winding.Approximation.compare
#print axioms LengthGrowth.Winding.Approximation.average
