import LengthGrowth.ActualFlow.EndReduced

/-! A real primitive of a complex L² class on the positive half-line.
The primitive is extended by zero to the negative axis. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

def readPrimitive (f : H) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..(max x 0), (f y).re

theorem read_prim (f : H) (x : ℝ) :
    readPrimitive f x = (prim f (max x 0)).re :=
  Complex.reCLM.intervalIntegral_comp_comm
    (interval_L2 (Lp.memLp f) le_rfl (le_max_right x 0)).1

theorem read_sub (f g : H) (x : ℝ) :
    readPrimitive (f-g) x = readPrimitive f x - readPrimitive g x := by
  have hx := le_max_right x 0
  have he : ⇑(f - g) =ᵐ[volume.restrict (uIoc (0:ℝ) (max x 0))] (⇑f - ⇑g) := by
    rw [uIoc_of_le hx]
    exact ae_mono (Measure.restrict_mono (fun _ hy => hy.1) le_rfl) (Lp.coeFn_sub f g)
  rw [read_prim, read_prim, read_prim, ← Complex.sub_re, prim, prim, prim,
    intervalIntegral.integral_congr_ae_restrict he,
    ← intervalIntegral.integral_sub (interval_L2 (Lp.memLp f) le_rfl hx).1
      (interval_L2 (Lp.memLp g) le_rfl hx).1]
  rfl

theorem read_bound (f : H) (x : ℝ) :
    |readPrimitive f x| ≤ Real.sqrt (max x 0) * ‖f‖ := by
  rw [read_prim]
  exact (Complex.abs_re_le_norm _).trans (prim_bound f _ (le_max_right x 0))

theorem read_holder (f : H) (x y : ℝ) :
    |readPrimitive f x - readPrimitive f y| ≤ Real.sqrt |max x 0 - max y 0| * ‖f‖ := by
  have hh := holder (Lp.memLp f) (rep_ftc 0 f) (le_max_right y 0) (le_max_right x 0)
  rw [Lp.toLp_coeFn, rep, rep, add_sub_add_left_eq_sub] at hh
  rw [read_prim, read_prim, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hh

theorem read_diff (f g : H) (x y : ℝ) :
    |readPrimitive f x - readPrimitive g y| ≤
      Real.sqrt (max x 0) * ‖f-g‖ + Real.sqrt |max x 0 - max y 0| * ‖g‖ := by
  refine (abs_sub_le _ (readPrimitive g x) _).trans ?_
  rw [← read_sub]
  exact add_le_add (read_bound (f-g) x) (read_holder g x y)

theorem read_cont : Continuous (fun z : H × ℝ => readPrimitive z.1 z.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hc : Continuous (fun p : H × ℝ =>
      Real.sqrt (max p.2 0) * ‖p.1-z.1‖ + Real.sqrt |max p.2 0 - max z.2 0| * ‖z.1‖) := by
    fun_prop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun p : H × ℝ =>
    Real.sqrt (max p.2 0) * ‖p.1-z.1‖ + Real.sqrt |max p.2 0 - max z.2 0| * ‖z.1‖)
    (fun _ => norm_nonneg _) (fun p => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact read_diff p.1 z.1 p.2 z.2
  · simpa using hc.tendsto z

#print axioms read_sub
#print axioms read_cont

end LengthGrowth.RotatingFront.Rows.Join
