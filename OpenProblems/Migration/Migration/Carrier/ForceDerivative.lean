import Migration.Carrier.ForceBase

/-! # Direct differentiation of the geometric force yields the Jacobi operator -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

theorem K_zero_d (s : ℝ) : HasDerivAt (fun t => V.K t s) (V.dK s) 0 := by
  have d := V.speed_t (s := s) (t := 0) (by simp)
  apply ((V.det_t 0 s).div (d.pow 3) (by simp)).congr_deriv
  simp [dK,det1,metric1,speed1,aa]
  ring

theorem R_zero_d (s : ℝ) :
    HasDerivAt (fun t => V.R t s) (4*p s*V.aa s - k s*V.ax s + V.z s) 0 := by
  apply (((V.detX_zero_d s).mul (V.metric_t 0 s)).sub
    (((V.det_t 0 s).const_mul (3/2)).mul (V.mx_zero_d s))).congr_deriv
  simp [metric1]
  ring

theorem P_zero_d (s : ℝ) :
    HasDerivAt (fun t => V.P t s) (V.z s+k s^2*V.u s+3*k s*p s*V.v s) 0 := by
  have d := V.speed_t (s := s) (t := 0) (by simp)
  apply ((V.R_zero_d s).div (d.pow 6) (by simp)).congr_deriv
  simp [metric1,speed1,aa,ax]
  ring

theorem Rx_zero_d (s : ℝ) :
    HasDerivAt (fun t => V.Rx t s)
      (-(k s)^3*V.metric1 0 s + 3*p s*V.ax s - k s*V.axx s + V.r s) 0 := by
  apply ((((V.detXX_zero_d s).mul (V.metric_t 0 s)).sub
    (((V.detX_zero_d s).const_mul (1/2)).mul (V.mx_zero_d s))).sub
    (((V.det_t 0 s).const_mul (3/2)).mul (V.mxx_zero_d s))).congr_deriv
  simp
  ring

theorem numerator_zero_d (s : ℝ) :
    HasDerivAt (fun t => V.numerator t s) (V.J s) 0 := by
  apply ((((V.Rx_zero_d s).mul (V.metric_t 0 s)).sub
    (((V.R_zero_d s).const_mul 3).mul (V.mx_zero_d s))).add
    (((V.det_t 0 s).pow 3).div_const 2)).congr_deriv
  simp [metric1,det1,J,aa,ax,axx]
  ring

theorem force_zero_d (s : ℝ) : HasDerivAt (fun t => V.force t s) (V.J s) 0 := by
  have d := V.speed_t (s := s) (t := 0) (by simp)
  apply ((V.numerator_zero_d s).div (d.pow 9) (by simp)).congr_deriv
  simp

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.K_zero_d
#print axioms MigrationGeometry.Carrier.Jet.P_zero_d
#print axioms MigrationGeometry.Carrier.Jet.force_zero_d
