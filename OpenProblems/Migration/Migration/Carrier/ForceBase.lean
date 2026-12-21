import Migration.Carrier.GraphForce

/-! # Values at the zero graph and the linear coefficient of the two spatial derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

@[simp] theorem metric_base (s : ℝ) : V.metric 0 s = 1 := by simp [metric]
@[simp] theorem mx_base (s : ℝ) : V.mx 0 s = 0 := by simp [mx]
@[simp] theorem mxx_base (s : ℝ) : V.mxx 0 s = 0 := by simp [mxx]
@[simp] theorem det_base (s : ℝ) : V.det 0 s = k s := by simp [det]
@[simp] theorem detX_base (s : ℝ) : V.detX 0 s = p s := by simp [detX]
@[simp] theorem detXX_base (s : ℝ) : V.detXX 0 s = -(k s)^3/2 := by simp [detXX]
@[simp] theorem R_base (s : ℝ) : V.R 0 s = p s := by simp [R]
@[simp] theorem Rx_base (s : ℝ) : V.Rx 0 s = -(k s)^3/2 := by simp [Rx]
@[simp] theorem numerator_base (s : ℝ) : V.numerator 0 s = 0 := by simp [numerator,neg_div]
@[simp] theorem K_base (s : ℝ) : V.K 0 s = k s := by simp [K]
@[simp] theorem P_base (s : ℝ) : V.P 0 s = p s := by simp [P]
@[simp] theorem force_base (s : ℝ) : V.force 0 s = 0 := by simp [force]

theorem mx_zero_d (s : ℝ) : HasDerivAt (fun t => V.mx t s) (2*V.ax s) 0 := by
  apply (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul
    (((V.along_t 0 s).mul_const (V.ax s)).add
      ((V.across_t 0 s).mul_const (V.w s)))).congr_deriv
  simp

theorem mxx_zero_d (s : ℝ) : HasDerivAt (fun t => V.mxx t s) (2*V.axx s) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  apply ((d.const_mul 2).mul
    ((((V.along_t 0 s).mul_const (V.axx s)).add
      ((V.across_t 0 s).mul_const (V.z s))).add
        (d.mul_const (V.ax s^2 + V.w s^2)))).congr_deriv
  simp

theorem detX_zero_d (s : ℝ) :
    HasDerivAt (fun t => V.detX t s)
      (p s*V.metric1 0 s + k s*(2*V.ax s) + V.z s) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  apply (((((V.metric_t 0 s).const_mul (p s)).add
    ((V.mx_zero_d s).const_mul (k s))).add (d.mul_const (V.z s))).add
      ((d.pow 2).mul_const (V.det2x s))).congr_deriv
  simp

theorem detXX_zero_d (s : ℝ) :
    HasDerivAt (fun t => V.detXX t s)
      (-(k s)^3/2*V.metric1 0 s + 2*p s*(2*V.ax s) + k s*(2*V.axx s) + V.r s) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  apply ((((((V.metric_t 0 s).const_mul (-(k s)^3/2)).add
    ((V.mx_zero_d s).const_mul (2*p s))).add ((V.mxx_zero_d s).const_mul (k s))).add
      (d.mul_const (V.r s))).add ((d.pow 2).mul_const (V.det2xx s))).congr_deriv
  simp

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.detXX_zero_d
