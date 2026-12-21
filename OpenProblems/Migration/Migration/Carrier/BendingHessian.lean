import Migration.Carrier.HessianFlux

/-! # A classical second derivative of the geometric energy equals the periodic Jacobi form -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

theorem first_variation (h : Function.Periodic V.v (2*π)) :
    HasDerivAt V.bend 0 0 := by
  apply (V.bend_d (V.regular_near h)).congr_deriv
  have c : Continuous (V.density1 0) :=
    section_cont fun s => (V.density_cont (t := 0) (s := s) (by simp)).2.1
  have i := (V.hessian_period h).1 0
  rw [zero_add] at i
  exact (prim_eq V.firstFlux_d c (2*π)).trans (sub_eq_zero.mpr i)

theorem hessian (h : Function.Periodic V.v (2*π)) :
    HasDerivAt (deriv V.bend) V.energy 0 := by
  apply (V.bend_second h).congr_deriv
  have c : Continuous (V.density2 0) :=
    section_cont fun s => (V.density_cont (t := 0) (s := s) (by simp)).2.2
  have i := (V.hessian_period h).2 0
  rw [zero_add] at i
  have e := prim_eq V.secondFlux_d (c.sub (V.cv.mul V.cJ)) (2*π)
  rw [i,sub_self] at e
  apply sub_eq_zero.mp
  unfold energy
  rw [← intervalIntegral.integral_sub (g := fun s => V.v s * V.J s) (c.intervalIntegrable _ _)
    ((V.cv.mul V.cJ).intervalIntegrable _ _)]
  exact e

theorem initial_energy : V.bend 0 = stress * step := by
  rw [bend,V.graph_energy (t := 0) (by intro s; simp)]
  simp only [density,det,metric,along_zero,across_zero,speed_zero,one_pow,zero_pow
    (by decide : (2:ℕ) ≠ 0),zero_mul,add_zero,mul_one,div_one]
  rw [intervalIntegral.integral_div,square_integral]
  ring

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.first_variation
#print axioms MigrationGeometry.Carrier.Jet.hessian
#print axioms MigrationGeometry.Carrier.Jet.initial_energy
