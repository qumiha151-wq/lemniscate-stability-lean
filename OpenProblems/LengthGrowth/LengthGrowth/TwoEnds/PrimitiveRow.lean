import LengthGrowth.TwoEnds.SignedResidual

/-! # The primitive as a norm-continuous family of linear functionals on L² -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

def readIntegral (x : ℝ) : H →L[ℂ] ℂ where
  toFun g := rep 0 g (max x 0)
  map_add' f g := by simpa only [zero_add] using rep_add 0 f 0 g _ (le_max_right x 0)
  map_smul' c f := by simpa only [smul_zero,RingHom.id_apply,smul_eq_mul] using rep_smul c 0 f _ (le_max_right x 0)
  cont := (rep_cont _ (le_max_right x 0)).comp (continuous_const.prodMk continuous_id)

def primRow (x : ℝ) := readIntegral x - readIntegral 0

theorem primRow_apply (g : H) (hs : 0 ≤ s) : primRow s g = prim g s := by
  change rep 0 g (max s 0) - rep 0 g (max 0 0) = _
  rw [max_eq_left hs,max_self]
  exact rep_ftc 0 g 0 s le_rfl hs

theorem primRow_norm (hs : 0 ≤ s) : ‖primRow s‖ ≤ Real.sqrt s := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro g
  rw [primRow_apply g hs]
  exact prim_bound g s hs

theorem primRow_cont : Continuous primRow := by
  refine Continuous.sub ?_ continuous_const
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have b (t : ℝ) : ‖readIntegral t - readIntegral s‖ ≤ Real.sqrt |max t 0 - max s 0| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro g
    have h := holder (Lp.memLp g) (rep_ftc 0 g) (le_max_right s 0) (le_max_right t 0)
    rw [Lp.toLp_coeFn] at h
    exact h
  refine (tendsto_iff_norm_sub_tendsto_zero (f := readIntegral) (b := readIntegral s)
    (a := 𝓝 s)).mpr ?_
  refine squeeze_zero (fun t => norm_nonneg (readIntegral t - readIntegral s)) b ?_
  have c : Continuous (fun t : ℝ => Real.sqrt |max t 0 - max s 0|) := by fun_prop
  simpa using c.tendsto s

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.primRow_apply
#print axioms LengthGrowth.TwoEnds.Cut.primRow_cont
