import LengthGrowth.Inflections.CompactTests

/-! # Contractivity of averages with positive densities -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding


theorem average_comparison {L D ε : ℝ} {v f g : ℝ → ℝ} (h : 0 < L)
    (c : Continuous v) (p : ∀ u, 0 < v u) (a : Continuous f) (b : Continuous g)
    (m : ∀ x, |f x - D*g x| ≤ ε) :
    |(∫ u in (0:ℝ)..L, v u*f u)/(∫ u in (0:ℝ)..L, v u) -
      D*((∫ u in (0:ℝ)..L, v u*g u)/(∫ u in (0:ℝ)..L, v u))| ≤ ε := by
  have pos := intervalIntegral.integral_pos h c.continuousOn (fun x _ => (p x).le)
    ⟨0,left_mem_Icc.mpr h.le,p 0⟩
  have i : Continuous (fun x => v x*f x) := c.mul a
  have j : Continuous (fun u => D*(v u*g u)) := continuous_const.mul (c.mul b)
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (i.intervalIntegrable _ _) (j.intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs h.le).trans
  apply intervalIntegral.integral_mono_on h.le
    ((i.sub j).abs.intervalIntegrable _ _)
    ((continuous_const.mul c).intervalIntegrable _ _)
  intro x _
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [show v x*f x-D*(v x*g x) = v x*(f x-D*g x) by ring,
    abs_mul,abs_of_pos (p x),mul_comm ε]
  exact mul_le_mul_of_nonneg_left (m x) (p x).le

theorem circle_comparison {D ε : ℝ} {f g : ℂ → ℝ} (a : Continuous f) (b : Continuous g)
    (m : ∀ x, |f (circle x) - D*g (circle x)| ≤ ε) :
    |uniform f - D*uniform g| ≤ ε := by
  have h := average_comparison (v:=fun _ => (1:ℝ)) (L:=2*Real.pi)
    (by positivity) continuous_const (fun _ => zero_lt_one)
      (a.comp circle_cont) (b.comp circle_cont) m
  simpa only [uniform, Function.comp_apply, one_mul, intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,mul_one] using h

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.average_comparison
#print axioms LengthGrowth.Inflections.circle_comparison
