import LengthGrowth.Inflections.SeparationBound

/-! # Order of the derivative multiplier as a function of arclength -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

theorem clock_covers {s : ℝ} (hs : s ∈ Icc (0:ℝ) 48) :
    ∃ t ∈ Icc (0:ℝ) π, Barrier.clock t = s := by
  have hc : Continuous Barrier.clock := continuous_iff_continuousAt.mpr fun t =>
    (clock_deriv t).continuousAt
  exact intermediate_value_Icc pi_pos.le hc.continuousOn (by rw [clock_zero,clock_stop]; exact hs)

theorem alpha_formula (t : ℝ) :
    draw alpha t = (14056182 + 15820317*cos (π-t)) / 4194304 := by
  norm_num [draw,alpha,mode,mix,wave,grid]
  ring

theorem alpha_order {s t : ℝ} (h : Barrier.clock s ≤ Barrier.clock t) :
    draw alpha s ≤ draw alpha t := by
  have g : wave 1 s ≤ wave 1 t := by
    apply le_of_mul_le_mul_left _ (show 0 < 12+2*wave 1 s+2*wave 1 t by
      have u := factor_lo s
      have v := factor_lo t
      unfold factor at u v
      linarith only [u,v])
    unfold Barrier.clock at h
    linarith
  rw [alpha_formula,alpha_formula]
  simp only [wave,Nat.cast_one,one_mul] at g
  linarith

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.clock_covers
#print axioms LengthGrowth.Inflections.alpha_order
