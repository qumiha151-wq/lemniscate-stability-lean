import LengthGrowth.Winding.Average

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {L C ε : ℝ} {K k : ℝ → ℝ} {X T P : ℝ → ℂ}

/-- Distance to the unit circle. -/
def defect (w : ℂ) := |‖w‖ - 1|

theorem defect_test : Test defect := by
  intro u v
  apply (abs_abs_sub_abs_le_abs_sub (‖u‖-1) (‖v‖-1)).trans
  rw [sub_sub_sub_cancel_right]
  exact abs_norm_sub_norm_le u v

theorem defect_mean : uniform defect = 0 := by
  simp [uniform,defect,circle_norm]

theorem Arc.dist (a : Arc L k X T) {z : ℝ} (hz : 0 ≤ z) : ‖X z‖ ≤ L*z := by
  have d := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (a.dx x).hasDerivWithinAt)
    (C := L) (fun x _ => by
      rw [norm_mul,a.unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a.pos])
    (mem_univ 0) (mem_univ z)
  simpa only [a.start,sub_zero,Real.norm_eq_abs,abs_of_nonneg hz] using d

/-- Every unit-speed arc from the origin pays at least half a unit of
unaveraged radial discrepancy as soon as its length is at least one. -/
theorem Arc.lower (a : Arc L k X T) (hl : 1 ≤ L) :
    1/2 ≤ L * ∫ z in (0:ℝ)..1, defect (X z) := by
  have hp := a.pos
  have he : (∫ z in (0:ℝ)..L⁻¹, 1-L*z) = (1/2)*L⁻¹ := by
    have hd (x : ℝ) : HasDerivAt (fun z => z - (L*z^2)/2) (1-L*x) x := by
      apply ((hasDerivAt_id' x).sub ((((hasDerivAt_id' x).pow 2).const_mul L).div_const
        2)).congr_deriv
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous (fun x => 1-L*x) by fun_prop).intervalIntegrable _ _)]
    field_simp
    ring
  have hc : Continuous (fun z => defect (X z)) := defect_test.cont.comp a.cont
  have hi : 0 ≤ L⁻¹ := by positivity
  have h₁ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have p : (1/2)*L⁻¹ ≤ ∫ z in (0:ℝ)..L⁻¹, defect (X z) := by
    rw [← he]
    apply intervalIntegral.integral_mono_on hi
      ((show Continuous (fun x => 1-L*x) by fun_prop).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro z hz
    unfold defect
    linarith only [neg_le_abs (‖X z‖-1),a.dist hz.1]
  have q := p.trans (intervalIntegral.integral_mono_interval le_rfl hi h₁
    (Eventually.of_forall fun _ => abs_nonneg _) (hc.intervalIntegrable _ _))
  apply le_trans _ (mul_le_mul_of_nonneg_left q hp.le)
  exact le_of_eq (by field_simp)

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.defect_test
#print axioms LengthGrowth.Winding.defect_mean
#print axioms LengthGrowth.Winding.Arc.dist
#print axioms LengthGrowth.Winding.Arc.lower
