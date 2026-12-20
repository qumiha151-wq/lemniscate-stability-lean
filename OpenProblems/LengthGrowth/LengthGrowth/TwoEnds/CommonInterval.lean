import LengthGrowth.TwoEnds.SeedReadings

/-! # Comparison on one common interval cancels the two angle offsets exactly -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

theorem truncate_extend (a : Profile) (l : 1 ≤ L) {S : ℝ} (i : L ≤ S) :
    bend S (truncated a L) = bend L (truncated a L) + (S-L) := by
  have j := truncated_cont a L
  have d : (∫ x in L..S, truncated a L x) = S-L := by
    have e : EqOn (truncated a L) (fun _ => (1:ℝ)) (uIcc L S) := by
      rw [uIcc_of_le i]
      intro x h
      rw [truncated,core_zero l (by linarith [h.1]),zero_mul,add_zero]
    rw [intervalIntegral.integral_congr e,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  rw [← d,bend,bend,intervalIntegral.integral_add_adjacent_intervals
    (j.intervalIntegrable 0 L) (j.intervalIntegrable L S)]

theorem absorb_angle : ∀ᶠ R : ℝ in atTop,
    (2/10^10 * exp (14-R/128)) * (2*R) ≤ exp (-R/256) := by
  have v : Tendsto (fun R : ℝ => R/256) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have m := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp v).const_mul
    (1024/10^10*exp 14)
  rw [mul_zero] at m
  filter_upwards [m.eventually (gt_mem_nhds zero_lt_one)] with R i
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (exp_pos (-R/256)).le i.le)
  rw [show 14-R/128=14+ -(R/256)+ -R/256 by ring,exp_add,exp_add]
  simp only [Function.comp_apply,pow_one]
  ring

theorem common_interval (ha : Matching.Front a) :
    ∀ᶠ R : ℝ in atTop, ∀ L ∈ Icc (R/2) (2*R),
      |bend L (truncated a L) + (2*R-L) - bend (2*R) a.k| ≤ exp (-R/256) := by
  have k : Continuous a.k := continuous_iff_continuousAt.mpr fun s => (a.dk s).continuousAt
  filter_upwards [eventually_ge_atTop (1792:ℝ),absorb_angle] with R h i
  intro L j
  have l : 896 ≤ L := by linarith [j.1]
  have d : 0 ≤ 2*R := by linarith
  rw [← truncate_extend a (by linarith : 1 ≤ L) j.2,bend,bend,
    ← intervalIntegral.integral_sub ((truncated_cont a L).intervalIntegrable _ _)
      (k.intervalIntegrable _ _),← Real.norm_eq_abs]
  apply le_trans _ i
  have r := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*R) (f:=fun x => truncated a L x - a.k x) (C:=2/10^10 * exp (14-R/128)) (by
      intro x _
      rw [Real.norm_eq_abs]
      apply (truncation_point ha l x).trans
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [j.1])) (by positivity))
  simpa only [sub_zero,abs_of_nonneg d] using r

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.truncate_extend
#print axioms LengthGrowth.TwoEnds.common_interval
