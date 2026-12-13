import Migration.ScalarBlend

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle



namespace Harmonic

variable {n : ℕ} (a b : Harmonic) (t : Fin n → Harmonic)

def majorant (k : ℤ) : ℝ :=
  max ‖a.c k‖ ‖b.c k‖ + 2 * ∑ j, ‖(t j).c k‖

theorem blend_norm {h s : ℝ} (hh : 0 < h) (hs : s ∈ Icc 0 h) (k : ℤ) :
    ‖(a.blend b t h s).c k‖ ≤ a.majorant b t k := by
  have r := div_nonneg hs.1 hh.le
  have v := (div_le_one hh).mpr hs.2
  have y : 1 - 2*s/h ∈ Icc (-1:ℝ) 1 := by
    rw [mul_div_assoc]
    constructor <;> linarith only [r,v]
  let M := max ‖a.c k‖ ‖b.c k‖
  simp only [majorant,blend,plus,times,collect]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg r,abs_of_nonneg (sub_nonneg.mpr v)]
    have h₁ : s/h * ‖a.c k‖ ≤ s/h * M :=
      mul_le_mul_of_nonneg_left (le_max_left ..) r
    have h₂ : (1-s/h) * ‖b.c k‖ ≤ (1-s/h) * M :=
      mul_le_mul_of_nonneg_left (le_max_right ..) (sub_nonneg.mpr v)
    exact (add_le_add h₁ h₂).trans_eq (show s/h*M+(1-s/h)*M = M by ring)
  · rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (weight y _) (norm_nonneg _)

theorem blend_sq (S : Finset ℤ) {h s : ℝ} (hh : 0 < h) (hs : s ∈ Icc 0 h) :
    ∑ k ∈ S, ((k:ℝ)*‖(a.blend b t h s).c k‖)^2 ≤
      ∑ k ∈ S, ((k:ℝ)*a.majorant b t k)^2 := by
  apply Finset.sum_le_sum
  intro k _
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (a.blend_norm b t hh hs k) 2) (sq_nonneg _)

end Harmonic


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Harmonic.blend_norm
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Harmonic.blend_sq
