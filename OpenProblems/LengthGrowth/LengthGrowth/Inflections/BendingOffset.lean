import LengthGrowth.Inflections.BendingTail
import LengthGrowth.Winding.PhaseAtInfinity

/-! # The rescaled quarter energy has a constant correction after its leading term -/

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

variable {a : Profile} {C R B η : ℝ} {l : ℝ → ℝ}
variable {W : LoopData} {Q : ℝ → ℝ → ℝ}

variable (e : Evolution a C R B η l W Q)
include e

theorem error_vanishes : Tendsto (fun t => B * Real.exp (-η*t)) atTop (𝓝 0) := by
  simpa only [mul_zero,Function.comp_apply,id_eq] using
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos e.rate))).const_mul B

theorem point_square {t z : ℝ} (ht : 0 ≤ t) (hz : z ∈ Icc (0:ℝ) 1)
    (v : B*Real.exp (-η*t) < 1) :
    |(W t 0 z)^2 - (a.k (l t*z))^2| ≤ B*Real.exp (-η*t)*(2*C+3) := by
  have g := e.bound t ht z hz
  have m := (g.trans v.le)
  have k := uniform_k e (mul_nonneg (zero_le_one.trans (e.flow.lower t)) hz.1)
  rw [sq_sub_sq,abs_mul,mul_comm |W t 0 z + a.k (l t*z)|]
  have d : |W t 0 z + a.k (l t*z)| ≤ 2*C+3 := by
    rw [abs_le] at m k ⊢
    constructor <;> linarith
  exact mul_le_mul g d (abs_nonneg _) ((abs_nonneg _).trans g)

theorem quarter_offset :
    Tendsto (fun t => l t*((∫ z in (0:ℝ)..1, (W t 0 z)^2)-1))
      atTop (𝓝 (bendOffset a)) := by
  have v : Tendsto (fun t => l t * ((∫ z in (0:ℝ)..1, (W t 0 z)^2) -
      (∫ z in (0:ℝ)..1, (a.k (l t*z))^2))) atTop (𝓝 0) := by
    have g := e.limits.2.1.mul_const (2*C+3)
    rw [zero_mul] at g
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) _ g
    filter_upwards [eventually_ge_atTop (0:ℝ),(error_vanishes e).eventually_lt_const one_pos]
      with t ht b
    have h := cont_k a
    have i : Continuous (W t 0) := continuous_iff_continuousAt.mpr fun x =>
      (e.flow.mode_slope ht x).continuousAt
    have u : Continuous (fun z => (W t 0 z)^2) := i.pow 2
    have w : Continuous (fun z => (a.k (l t*z))^2) := by fun_prop
    have p := zero_le_one.trans (e.flow.lower t)
    rw [sub_zero,norm_mul,Real.norm_eq_abs,abs_of_nonneg p,
      ← intervalIntegral.integral_sub (u.intervalIntegrable _ _) (w.intervalIntegrable _ _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ p
    have d := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
      (f:=fun z => (W t 0 z)^2 - (a.k (l t*z))^2)
      (C:=B*Real.exp (-η*t)*(2*C+3)) (by
        intro z hz
        rw [uIoc_of_le zero_le_one] at hz
        rw [Real.norm_eq_abs]
        exact point_square e ht ⟨hz.1.le,hz.2⟩ b)
    simpa only [sub_zero,abs_one,mul_one] using d
  have q := v.add (bend_profile e)
  rw [zero_add] at q
  apply q.congr
  intro t
  ring

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.error_vanishes
#print axioms LengthGrowth.Inflections.quarter_offset
