import LengthGrowth.Inflections.SixInflections
import LengthGrowth.Winding.Evolution

/-! # The integral of the excess squared curvature is absolutely convergent -/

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


def bendOffset (a : Profile) := ∫ s in Ioi (0:ℝ), (a.k s)^2 - 1

theorem cont_k (a : Profile) : Continuous a.k :=
  continuous_iff_continuousAt.mpr fun s => (a.dk s).continuousAt

variable (e : Evolution a C R B η l W Q)
include e

theorem uniform_k {s : ℝ} (h : 0 ≤ s) : |a.k s| ≤ C+1 := by
  have i : Real.exp (-(1/8)*s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have j := (e.profile_end.curve s h).trans
    (mul_le_of_le_one_right (zero_le_one.trans e.profile_end.one) i)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp j).1],by linarith [(abs_le.mp j).2]⟩

theorem tail_integrable :
    IntegrableOn (fun s => (a.k s)^2-1) (Ioi (0:ℝ)) := by
  have k := cont_k a
  apply (integral_tail (C:=C*(C+2)) (f:=fun s => (a.k s)^2-1)
    (by fun_prop) ?_ (le_refl 0)).1
  intro s h
  have t := (abs_add_le (a.k s) 1).trans (by rw [abs_one]; linarith [uniform_k e h] :
    |a.k s| + |(1:ℝ)| ≤ C+2)
  rw [show (a.k s)^2-1 = (a.k s-1)*(a.k s+1) by ring,abs_mul]
  apply (mul_le_mul (e.profile_end.curve s h) t (abs_nonneg _) (by
    have := e.profile_end.one; positivity)).trans
  unfold Winding.tail
  exact le_of_eq (by ring)

theorem bend_profile :
    Tendsto (fun t => l t*((∫ z in (0:ℝ)..1, (a.k (l t*z))^2)-1))
      atTop (𝓝 (bendOffset a)) := by
  have v := intervalIntegral_tendsto_integral_Ioi 0 (tail_integrable e) e.limits.1
  apply v.congr
  intro t
  have i : 0 < l t := zero_lt_one.trans_le (e.flow.lower t)
  have b : Continuous (fun s => (a.k s)^2) := (cont_k a).pow 2
  rw [intervalIntegral.integral_sub (b.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
    intervalIntegral.integral_comp_mul_left (fun z => (a.k z)^2) i.ne',mul_zero,mul_one,
    smul_eq_mul,smul_eq_mul]
  field_simp
  ring

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.tail_integrable
#print axioms LengthGrowth.Inflections.bend_profile
