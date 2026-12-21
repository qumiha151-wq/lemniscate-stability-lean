import Migration.Carrier.RestDifferential

/-! # The frozen real linear map in all five directions, including time and tangential components -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {z : ℂ}

def frozen (z : ℂ) : Fields := (z,0,0,0,0)

theorem zero_ratio (u : z ≠ 0) (h j : ℂ) :
    HasDerivAt (fun s => path 0 j s / path z h s) (j/z) 0 := by
  apply ((path_d 0 j 0).div (path_d z h 0) (by rwa [path_zero])).congr_deriv
  simp only [path_zero,zero_mul,sub_zero]
  field_simp

theorem weight_d {f : ℝ → ℂ} {h : ℂ} {s : ℝ} (d : HasDerivAt f h s) :
    HasDerivAt (fun t => weight (f t)) (h*conj (f s)^2 + f s * (2*conj (f s)*conj h)) s := by
  apply (d.mul ((conj_d d).pow 2)).congr_deriv
  simp

theorem frozen_motion (u : z ≠ 0) (x : ℝ) (h j w : ℂ) :
    HasDerivAt (fun s => transverse x (weight (path z h s)*path 0 w s -
      ((3*stress:ℝ):ℂ)*conj (path 0 j s/path z h s)))
      (transverse x (weight z*w - ((3*stress:ℝ):ℂ)*conj (j/z))) 0 := by
  apply transverse_d
  apply (((weight_d (path_d z h 0)).mul (path_d 0 w 0)).sub
    ((conj_d (zero_ratio u h j)).const_mul _)).congr_deriv
  simp [path_zero]

theorem frozen_jac (u : z ≠ 0) (x : ℝ) (h j b c w : ℂ) :
    jac x (frozen z) (h,j,b,c,w) =
      transverse x (weight z*w - ((3*stress:ℝ):ℂ)*conj (j/z)) +
        ((c/z).im - k x*(b/z).re) := by
  have d := frozen_rest (zero_ratio u h j) (zero_ratio u h b) (zero_ratio u h c)
    (by simp [path_zero]) (by simp [path_zero]) x
  have l := (frozen_motion u x h j w).add d
  have y := jac_path (p := frozen z) x u (h,j,b,c,w)
  simp only [frozen,law,first,second,Prod.smul_mk,Prod.mk_add_mk,Complex.real_smul] at y
  exact y.unique l

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.zero_ratio
#print axioms MigrationGeometry.Carrier.Modulation.weight_d
#print axioms MigrationGeometry.Carrier.Modulation.frozen_motion
#print axioms MigrationGeometry.Carrier.Modulation.frozen_jac
