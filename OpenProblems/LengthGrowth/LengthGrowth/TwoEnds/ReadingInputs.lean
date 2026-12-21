import LengthGrowth.TwoEnds.BothEstimates
import LengthGrowth.ActualFlow.ArcRemainder
import LengthGrowth.ActualFlow.ReadInitial

/-! # L² coordinate representatives for the two closing measurements -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

def re (u : H) (x : ℝ) := (u x).re

theorem re_int (b : 0 ≤ R) (u : H) : IntervalIntegrable (re u) volume 0 R := by
  have h := (interval_L2 (Lp.memLp u) le_rfl b).1
  exact ⟨h.1.re,h.2.re⟩

theorem re_mass {R : ℝ} (hR : 0 ≤ R) (u : H) :
    massNorm R (re u) ≤ Real.sqrt R * ‖u‖ := by
  let f (x : ℝ) := ((|(u x).re| : ℝ) : ℂ)
  have hc : Continuous (fun z : ℂ => ((|z.re| : ℝ) : ℂ)) := by fun_prop
  have h (x : ℝ) : ‖f x‖ ≤ ‖u x‖ := by
    rw [show f x = ((|(u x).re| : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_abs]
    exact Complex.abs_re_le_norm _
  have hf : MemLp f 2 half :=
    (Lp.memLp u).of_le (hc.comp_aestronglyMeasurable (Lp.memLp u).1)
      (Filter.Eventually.of_forall h)
  have hn : ‖hf.toLp f‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    exact h x
  have hi := (interval_L2 hf le_rfl hR).2
  unfold f at hi
  rw [sub_zero, intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs] at hi
  exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)))

theorem re_diff (b : 0 ≤ R) (x y : H) :
    massNorm R (re x - re y) ≤ sqrt R * ‖x-y‖ := by
  have e : re x - re y =ᵐ[volume.restrict (Ioc 0 R)] re (x-y) := by
    have k : volume.restrict (Ioc 0 R) ≤ half := Measure.restrict_mono (fun _ h => h.1) le_rfl
    filter_upwards [ae_mono k (Lp.coeFn_sub x y)] with t ht
    simp only [Pi.sub_apply,re,ht,Complex.sub_re]
  rw [massNorm_congr b e]
  exact re_mass b _

theorem mass_pos (b : 0 ≤ R) (f : ℝ → ℝ) : 0 ≤ massNorm R f :=
  intervalIntegral.integral_nonneg b (fun x _ => abs_nonneg (f x))

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.re_mass
#print axioms LengthGrowth.TwoEnds.Closing.re_diff
