import Migration.QuarterHarmonicBound
import Migration.QuarterPrimitiveParts
import Migration.QuarterDerivativeWeight

/-! Moment bounds for a center and the two nonlocal terms in its
linearization. The largest product requiring a separate estimate is V². -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.PrimitiveBounds
open _root_.MigrationGeometry.RestartDuhamel.Field Quarter
variable {h : ℝ}
set_option maxHeartbeats 1200000

def sqSlope (a : Spectrum h) := product (tangentRate a) (tangentRate a)
def cubeSlope (a : Spectrum h) := product (sqSlope a) (tangentRate a)

def size (x : Spectrum h) := ‖encode (by norm_num : (1:ℝ)≤2048) x‖

theorem size_nonneg (x : Spectrum h) : 0≤size x := norm_nonneg _

theorem first_bound (x : Spectrum h) : ‖tangentRate x‖ ≤ 2048*size x :=
  tangent_gain (by norm_num) x

theorem second_bound (x : Spectrum h) : ‖secondRate x‖ ≤ 4194304*size x := by
  apply (second_gain (by norm_num : (1:ℝ)≤2048) x).trans_eq
  norm_num [size]

structure Moments (a : Spectrum h) : Prop where
  v : ‖tangentRate a‖ ≤ 965
  w : ‖secondRate a‖ ≤ 185000
  p : ‖sqSlope a‖ ≤ 272000
  w2 : Energy (secondRate a) 61000000
  p2 : Energy (sqSlope a) 91000000
  high : ∃ j f : Spectrum h, Diff (secondRate a) j ∧ Diff j f ∧
    ‖j‖ ≤ 54000000 ∧ ‖f‖ ≤ 19000000000 ∧ Flat f 110000000

theorem product_bound {a b : Spectrum h} {A B : ℝ} (ha : ‖a‖≤A) (hb : ‖b‖≤B) :
    ‖product a b‖ ≤ A*B :=
  (product_norm ..).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem mixed_bound {a : Spectrum h} {A B : ℝ} (ha : ‖a‖≤A) (ha' : Flat a B)
    (x : Spectrum h) :
    ‖primitive (product a (angleSpectrum x))‖ ≤ (11*B+A/128)*size x := by
  have hx : ‖angleSpectrum x‖ ≤ size x := angle_gain (by norm_num) x
  have both := product_bound ha hx
  have e : 0≤B := (norm_nonneg _).trans (ha' 0)
  apply (harmonic_bound (flat_product ha' (angleSpectrum x))).trans
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx e) (by norm_num : (0:ℝ)≤11))
    (div_le_div_of_nonneg_right both (by norm_num : (0:ℝ)≤128))).trans_eq
  ring

namespace Moments
variable {a : Spectrum h} (m : Moments a)

include m

theorem stress :
    ‖primitive (stressSpectrum a)‖ ≤ 1730000000 := by
  have w := harmonic_bound (energy_product m.w2 m.w2)
  have p := harmonic_bound (energy_product m.p2 m.p2)
  change ‖primitive (product (secondRate a) (secondRate a) +
    (-1/2:ℝ) • product (sqSlope a) (sqSlope a))‖ ≤ _
  rw [prim_add,prim_scale]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_neg (by norm_num : (-1/2:ℝ)<0)]
  linarith only [w,p,product_bound m.w m.w,product_bound m.p m.p]

theorem second_term (x : Spectrum h) :
    ‖primitive (product (secondRate a) (secondRate x))‖ ≤ 1800000000*size x := by
  obtain ⟨j,f,dj,df,hj,hf,cap⟩ := m.high
  have h := mixed_bound hf cap x
  have step := (parts df (angle_diff x)).trans
    (add_le_add (mul_le_mul hj (show ‖angleSpectrum x‖ ≤ size x from angle_gain (by norm_num) x)
      (norm_nonneg _) (by norm_num)) h)
  apply (parts dj (tangent_diff x)).trans
  apply (add_le_add (mul_le_mul m.w (first_bound x) (norm_nonneg _) (by norm_num)) step).trans
  linarith only [size_nonneg x]

theorem first_term (x : Spectrum h) :
    ‖primitive (product (cubeSlope a) (tangentRate x))‖ ≤ 3950000000*size x := by
  have b := mixed_bound (product_bound m.p m.w) (energy_product m.p2 m.w2) x
  have eqn : product ((3:ℝ) • product (sqSlope a) (secondRate a)) (angleSpectrum x) =
      (3:ℝ) • product (product (sqSlope a) (secondRate a)) (angleSpectrum x) := by
    apply ext_field
    intro t y
    simp only [field_product,field_real_smul]
    ring
  have d : Diff (cubeSlope a) ((3:ℝ) • product (sqSlope a) (secondRate a)) :=
    cube_diff (tangent_diff a)
  apply (parts d (angle_diff x)).trans
  rw [eqn,prim_scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
  have cu : ‖cubeSlope a‖ ≤ 272000*965 := product_bound m.p m.v
  have z : ‖angleSpectrum x‖ ≤ size x := angle_gain (by norm_num) x
  apply (add_le_add (mul_le_mul cu z (norm_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤3))).trans
  linarith only [size_nonneg x]

end Moments
end MigrationGeometry.RestartDuhamel.PrimitiveBounds
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.Moments.first_term
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.Moments.second_term
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.Moments.stress
