import SolitonClassification.Limits.InflectionMoments
import SolitonClassification.Limits.UnifiedExcess

/-! # A quadratic upper bound for the limiting inflection count -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def quadraticCeiling (L : ℝ) := kappaStar*(1+allowance L^2)

theorem secant_weight {r : ℝ} (p : r∈Icc (0:ℝ) 1) (x : ℝ) :
    (1-r^2)*|cos x|+r^2≤ovalWeight r x := by
  have e : 0≤1-r^2 := by nlinarith [p.1,p.2]
  have i := mul_nonneg (mul_nonneg e (sq_nonneg r)) (sq_nonneg (1-|cos x|))
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans (weight_lower r x))
  rw [weight_sq]
  calc
    _ ≤ (1-r^2)*|cos x|^2+r^2 := by linarith
    _ = _ := by
      rw [sq_abs]
      linear_combination -r^2*sin_sq_add_cos_sq x

theorem perimeter_secant {r : ℝ} (p : r∈Icc (0:ℝ) 1) :
    4+2*r^2≤ovalMoment r 1 := by
  have h : (0:ℝ)≤2*π := by positivity
  have j : IntervalIntegrable (ovalWeight r) volume 0 (2*π) :=
    (weight_cont r).intervalIntegrable _ _
  have k : IntervalIntegrable (fun x => |cos x|) volume 0 (2*π) :=
    continuous_cos.abs.intervalIntegrable _ _
  have i := intervalIntegral.integral_mono_on h
    ((k.const_mul (1-r^2)).add (intervalIntegrable_const (c:=r^2))) j
    (fun x _ => secant_weight p x)
  rw [intervalIntegral.integral_add (k.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,flat_first,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero] at i
  simp only [ovalMoment,pow_one]
  linarith [mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg r)]

theorem angular_allowance {L : ℝ} (h : 4*halfTime≤L) :
    omega0*L-2≤1+allowance L^2 := by
  have i := allowance_one L h
  have j : halfTime*omega0=1 := one_div_mul_cancel omega0_pos.ne'
  have e : L-4*halfTime=(allowance L-1)*((1-γ)*(2*halfTime)) := by
    rw [sub_mul,allowance_eq,minLength]
    linarith [cross_duration]
  have k := congrArg (fun x => omega0*x) e
  rw [show omega0*((allowance L-1)*((1-γ)*(2*halfTime)))=
      2*(allowance L-1)*(1-γ)*(halfTime*omega0) by ring,j] at k
  linarith [sq_nonneg (allowance L-1),mul_nonneg (sub_nonneg.mpr i) γ_pos.le]

theorem ClosedTrace.frequency_ceiling {Y W : ℝ → ℂ} {L : ℝ}
    (g : ClosedTrace Y W L) (a : FullTrace Y W) :
    frequency W 0 L≤quadraticCeiling L := by
  rcases a.ellipse_or_chain with e|h
  · obtain ⟨q,m⟩ := g.ellipse_moments e
    have k := mul_le_mul_of_nonneg_left (perimeter_secant (Ioc_subset_Icc_self e.ratio_bounds))
      (Nat.cast_nonneg (α:=ℝ) q)
    have i : 1≤(q:ℝ) := by exact_mod_cast m.positive
    have j : omega0*L=(q:ℝ)*ovalMoment (ratio Y) 1 := by
      rw [m.length,←mul_assoc,mul_div_cancel₀ _ omega0_pos.ne']
    rw [m.frequency_eq,quadraticCeiling,mul_comm kappaStar]
    exact mul_le_mul_of_nonneg_right (by linarith [angular_allowance (g.ellipse_lower e)]) kappa_pos.le
  rw [frequency,quadraticCeiling,←kappa_value,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.cubic g).2.2
    (div_nonneg (Real.sqrt_nonneg _) cycle_pos.le)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.ClosedTrace.frequency_ceiling
