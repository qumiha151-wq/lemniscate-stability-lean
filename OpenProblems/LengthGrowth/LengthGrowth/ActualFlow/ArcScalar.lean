import LengthGrowth.ActualFlow.GateMain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A scalar Taylor estimate valid without smallness of the angle.
All smallness conditions are imposed only at the final inversion. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

def cosError (a b : ℝ) : ℝ :=
  Real.cos (a+b) - Real.cos a + Real.sin a * b

theorem cosError_cont {X : Type} [TopologicalSpace X] {f g : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => cosError (f x) (g x)) s :=
  ((Real.continuous_cos.comp_continuousOn (hf.add hg)).sub
    (Real.continuous_cos.comp_continuousOn hf)).add ((Real.continuous_sin.comp_continuousOn hf).mul hg)

theorem cosError_diff (a x y : ℝ) :
    |cosError a x - cosError a y| ≤ (|x|+|y|)*|x-y| := by
  let d (z : ℝ) := Real.sin a - Real.sin (a+z)
  let s := Icc (-(|x|+|y|)) (|x|+|y|)
  have hx : x ∈ s := abs_le.mp (le_add_of_nonneg_right (abs_nonneg _))
  have hy : y ∈ s := abs_le.mp (le_add_of_nonneg_left (abs_nonneg _))
  have hd (z) : HasDerivAt (cosError a) (d z) z := by
    have h := ((((hasDerivAt_id' z).const_add a).cos).sub_const (Real.cos a)).add
      ((hasDerivAt_id' z).const_mul (Real.sin a))
    rw [show d z = -Real.sin (a+z) * 1 - 0 + Real.sin a * 1 by unfold d; ring, sub_zero]
    exact h
  have hb (z) (hz : z ∈ s) : ‖d z‖ ≤ |x|+|y| := by
    rw [Real.norm_eq_abs]
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [show a - (a+z) = -z by ring,abs_neg]
    exact abs_le.mpr hz
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-(|x|+|y|)) (|x|+|y|)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hd z).hasDerivWithinAt) hb hy hx

theorem cosError_quad (a x : ℝ) : |cosError a x| ≤ |x| * |x| := by
  simpa [cosError] using cosError_diff a x 0

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.cosError_diff
