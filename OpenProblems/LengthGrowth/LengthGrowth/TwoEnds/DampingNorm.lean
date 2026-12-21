import LengthGrowth.TwoEnds.GammaPair
import LengthGrowth.ActualFlow.EndDerivative

/-! # Exact L² norm of the endpoint integration weight on every time tail -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {p q : Speed}

theorem fade_sq (hs : 0 ≤ s) : fade η s ^ 2 = exp (-η*s) := by
  rw [fade,max_eq_left hs,sq,← exp_add]
  congr 1
  ring

theorem fade_mem (k : 0 < η) : MemLp (fade η) 2 half := by
  rw [memLp_two_iff_integrable_sq (fade_cont η).aestronglyMeasurable]
  refine (show Integrable (fun s => exp (-η*s)) half from
    integrableOn_exp_mul_Ioi (by linarith) 0).congr ?_
  filter_upwards [half_pos] with s hs
  exact (fade_sq hs.le).symm

def tail (k : 0 < η) (t : ℝ) : Speed :=
  ((fade_mem k).indicator (s := Ioi t) measurableSet_Ioi).toLp _

theorem tail_ae (k : 0 < η) (t : ℝ) :
    ⇑(tail k t) =ᵐ[half] (Ioi t).indicator (fade η) :=
  ((fade_mem k).indicator measurableSet_Ioi).coeFn_toLp

theorem tail_norm (k : 0 < η) (ht : 0 ≤ t) : ‖tail k t‖ = fade η t / sqrt η := by
  have e : ‖tail k t‖^2 = ∫ s in Ioi t, exp (-η*s) ∂half := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator (μ := half) (s := Ioi t) measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [tail_ae k t,half_pos] with s h hs
    rw [Real.inner_apply,h]
    by_cases b : s ∈ Ioi t
    · rw [indicator_of_mem b,indicator_of_mem b,← sq,fade_sq hs.le]
    · rw [indicator_of_notMem b,indicator_of_notMem b,zero_mul]
  unfold half at e
  rw [Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ht),
    integral_exp_mul_Ioi (by linarith : -η < 0),neg_div_neg_eq] at e
  apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (fade_pos _ _).le (sqrt_nonneg _))).mp
  rw [div_pow,Real.sq_sqrt k.le,fade_sq ht,e]

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.fade_mem
#print axioms LengthGrowth.TwoEnds.Motion.tail_norm
