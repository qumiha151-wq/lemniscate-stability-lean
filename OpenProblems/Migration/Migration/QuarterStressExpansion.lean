import Migration.QuarterCenterMoments

/-! A two-point expansion of the primitive on the complete encoded path
ball. Only the two linear terms need derivative estimates on the center. -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.PrimitiveBounds
open _root_.MigrationGeometry.RestartDuhamel.Field
variable {h : ℝ}
set_option maxHeartbeats 1400000

def secondRemainder (a x y : Spectrum h) :=
  secondRate x + secondRate y - (2:ℝ) • secondRate a

def cubeRemainder (a x y : Spectrum h) :=
  product (tangentRate x+tangentRate y) (sqSlope x+sqSlope y)
    - product ((2:ℝ) • tangentRate a) ((2:ℝ) • sqSlope a)

theorem primitive_expansion (a x y : Spectrum h) :
    primitive (stressSpectrum x) - primitive (stressSpectrum y) =
      (2:ℝ) • primitive (product (secondRate a) (secondRate (x-y))) +
      (-2:ℝ) • primitive (product (cubeSlope a) (tangentRate (x-y))) +
      primitive (product (secondRemainder a x y) (secondRate (x-y))) +
      (-1/2:ℝ) • primitive (product (cubeRemainder a x y) (tangentRate (x-y))) := by
  rw [←prim_sub,←prim_scale,←prim_scale,←prim_scale,←prim_add,←prim_add,←prim_add]
  apply congrArg primitive
  apply ext_field
  intro t s
  simp only [stressSpectrum,tangent_sub,second_sub,secondRemainder,cubeRemainder,cubeSlope,
    sqSlope,field_product,field_add,field_sub,field_real_smul]
  push_cast
  ring

structure Nearby (a x : Spectrum h) : Prop where
  vdiff : ‖tangentRate x-tangentRate a‖ ≤ 1/4000
  wdiff : ‖secondRate x-secondRate a‖ ≤ 1/2
  pdiff : ‖sqSlope x-sqSlope a‖ ≤ 1/2
  v : ‖tangentRate x‖ ≤ 966
  w : ‖secondRate x‖ ≤ 185001
  p : ‖sqSlope x‖ ≤ 272001

private theorem perturbed {a b : Spectrum h} {A B : ℝ}
    (diff : ‖a-b‖≤A) (cap : ‖b‖≤B) : ‖a‖ ≤ A+B :=
  (norm_le_norm_sub_add a b).trans (add_le_add diff cap)

theorem Moments.near {a x : Spectrum h} (m : Moments a)
    (close : size (x-a) ≤ 1/10000000) : Nearby a x := by
  have v : ‖tangentRate x-tangentRate a‖ ≤ 1/4000 := by
    rw [←tangent_sub]
    linarith only [first_bound (x-a),close]
  have w : ‖secondRate x-secondRate a‖ ≤ 1/2 := by
    rw [←second_sub]
    linarith only [second_bound (x-a),close]
  have vx : ‖tangentRate x‖ ≤ 966 := by linarith only [perturbed v m.v]
  have p : ‖sqSlope x-sqSlope a‖ ≤ 1/2 := by
    apply (product_change ..).trans
    apply (add_le_add (mul_le_mul vx v (norm_nonneg _) (by norm_num))
      (mul_le_mul v m.v (norm_nonneg _) (by norm_num))).trans
    norm_num
  exact ⟨v,w,p,vx,by linarith only [perturbed w m.w],by linarith only [perturbed p m.p]⟩

private theorem pair_gap {a x y : Spectrum h} {B : ℝ}
    (hx : ‖x-a‖≤B) (hy : ‖y-a‖≤B) :
    ‖x+y-(2:ℝ) • a‖ ≤ 2*B := by
  rw [two_smul,show x+y-(a+a)=x-a+(y-a) by abel,two_mul]
  exact (norm_add_le ..).trans (add_le_add hx hy)

theorem second_error {a x y : Spectrum h} (hx : Nearby a x) (hy : Nearby a y) :
    ‖secondRemainder a x y‖ ≤ 1 := (pair_gap hx.wdiff hy.wdiff).trans (by norm_num)

theorem cube_error {a x y : Spectrum h} (m : Moments a) (hx : Nearby a x) (hy : Nearby a y) :
    ‖cubeRemainder a x y‖ ≤ 2300 := by
  have v := (norm_add_le ..).trans (add_le_add hx.v hy.v)
  have p : ‖(2:ℝ) • sqSlope a‖ ≤ 2*272000 := by
    rw [two_smul,two_mul]
    exact (norm_add_le ..).trans (add_le_add m.p m.p)
  apply (product_change ..).trans
  apply (add_le_add (mul_le_mul v (pair_gap hx.pdiff hy.pdiff) (norm_nonneg _) (by norm_num))
    (mul_le_mul (pair_gap hx.vdiff hy.vdiff) p (norm_nonneg _) (by norm_num))).trans
  norm_num

theorem Moments.primitive_change {a x y : Spectrum h} (m : Moments a)
    (hx : Nearby a x) (hy : Nearby a y) :
    ‖primitive (stressSpectrum x) - primitive (stressSpectrum y)‖ ≤
      11600000000 * size (x-y) := by
  rw [primitive_expansion a x y]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans
  rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_neg (by norm_num : (-2:ℝ)<0),
    abs_of_neg (by norm_num : (-1/2:ℝ)<0)]
  have r := (prim_basic _).trans (product_bound (second_error hx hy) (second_bound (x-y)))
  have c := (prim_basic _).trans (product_bound (cube_error m hx hy) (first_bound (x-y)))
  linarith only [r,c,m.second_term (x-y),m.first_term (x-y),size_nonneg (x-y)]

end MigrationGeometry.RestartDuhamel.PrimitiveBounds
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.Moments.primitive_change
