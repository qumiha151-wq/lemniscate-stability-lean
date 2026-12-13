import Migration.ContinuationDrift
import Migration.ContinuationStability

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open GeometricRate

theorem dir_unit (x : ℝ) : ‖direction x‖ = 1 := by simp [direction, Complex.norm_exp]

theorem dir_lip (x y : ℝ) : ‖direction x-direction y‖ ≤ |x-y| := by
  have d (s : ℝ) := direction_rate (hasDerivAt_id' s)
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=direction) (C:=1) (fun u _ => (d u).differentiableAt)
    (fun u _ => by rw [(d u).deriv]; simp [dir_unit])
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs,one_mul] using h

def driftFactor (a v : ℝ) := (a:ℂ) + Complex.I*(v:ℂ)^3/2

theorem drift_factor_norm {B a v : ℝ} (hb : 1≤B) (ha : |a|≤16*B^3) (hv : |v|≤B) :
    ‖driftFactor a v‖ ≤ 17*B^3 := by
  have bp : 0<B := zero_lt_one.trans_le hb
  unfold driftFactor
  apply (norm_add_le ..).trans
  rw [norm_div, norm_mul, norm_pow]
  simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  linarith only [ha, pow_le_pow_left₀ (abs_nonneg _) hv 3,pow_nonneg bp.le 3]

theorem drift_factor_diff {B e a v b w : ℝ} (hb : 1≤B) (he : 0≤e)
    (ha : |a-b| ≤ 12*B^2*e) (hv : |v|≤B) (hw : |w|≤B) (hd : |v-w| ≤ 2*e) :
    ‖driftFactor a v - driftFactor b w‖ ≤ 15*B^2*e := by
  have bp := zero_lt_one.trans_le hb
  have t : |v^2+v*w+w^2| ≤ 3*B^2 := by
    apply (abs_add_le ..).trans
    apply le_trans (add_le_add (abs_add_le ..) le_rfl)
    rw [abs_mul,abs_pow,abs_pow]
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hv 2,pow_le_pow_left₀ (abs_nonneg _) hw 2,
      mul_le_mul hv hw (abs_nonneg _) bp.le]
  rw [show driftFactor a v - driftFactor b w =
    ((a-b:ℝ):ℂ) + Complex.I*((v-w:ℝ):ℂ)*((v^2+v*w+w^2:ℝ):ℂ)/2 from by
      unfold driftFactor; push_cast; ring]
  apply (norm_add_le ..).trans
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  linarith only [ha,mul_le_mul hd t (abs_nonneg _) (by positivity)]

theorem drift_product_diff {B e : ℝ} {z w : ℂ} {a b : ℝ} (hb : 1≤B) (he : 0≤e)
    (diff : ‖z-w‖ ≤ 15*B^2*e) (hw : ‖w‖ ≤ 17*B^3) (hd : |a-b| ≤ 2*e) :
    ‖z*direction a - w*direction b‖ ≤ 49*B^3*e := by
  rw [show z*direction a - w*direction b =
    (z-w)*direction a + w*(direction a-direction b) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,dir_unit,mul_one]
  have bp := zero_lt_one.trans_le hb
  linarith only [diff, mul_le_mul hw ((dir_lip a b).trans hd) (norm_nonneg _) (by positivity),
    mul_nonneg (mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hb)) he]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.dir_lip
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.drift_factor_diff
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.drift_product_diff
