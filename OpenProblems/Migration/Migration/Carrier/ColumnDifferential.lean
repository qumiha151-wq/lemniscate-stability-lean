import Migration.Carrier.ColumnSmooth

/-! # Second order remainder after exact cancellation in the first column -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Scale
variable {D : Scale} {x e : ℝ}

theorem restZ_derivative (u : D.z ≠ 0) (v : D.value e ≠ 0) (x : ℝ) (h : ℂ) :
    HasDerivAt (fun s : ℝ => (D.shift ((s:ℂ)*h)).remainder e x)
      (jacZ x e D h) 0 := by
  have d : Smooth (fun _ : ℝ => D) 0 := by constructor <;> exact contDiffAt_const
  have f : DifferentiableAt ℝ (restZ x e D) 0 :=
    fixed_arg_smooth (f := fun _ : ℝ => restZ x e D) (d.restZ (e := fun _ => e)
      (x := fun _ => x) contDiffAt_const contDiffAt_const u v)
  have b : HasDerivAt (fun s : ℝ => (s:ℂ)*h) h 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const h)
  have a : HasFDerivAt (restZ x e D) (jacZ x e D) (((0:ℝ):ℂ)*h) := by
    simp only [Complex.ofReal_zero,zero_mul]
    exact f.hasFDerivAt
  exact a.comp_hasDerivAt 0 b

theorem first_column (u : D.z ≠ 0) (v : D.value e ≠ 0)
    (p : D.V = ((3*stress:ℝ):ℂ)*phaseRate D.z D.a) (x : ℝ) (h : ℂ) :
    jac x (D.asFields e) (column h) =
      e * principalZ D.z D.a h x + e^2 * jacZ x e D h := by
  have a := (balance_d u p h x).const_mul e
  have b := (restZ_derivative u v x h).const_mul (e^2)
  exact (jac_path (p := D.asFields e) x v (column h)).unique
    ((a.add b).congr_of_eventuallyEq (shifted_eq u v x h))

theorem jacZ_period (e : ℝ) (D : Scale) :
    Function.Periodic (fun x => jacZ x e D) (2*π) := by
  intro x
  have a : restZ (x+2*π) e D = restZ x e D := by
    funext q
    simp only [restZ,remainder,tailTerm,transverse,T_period x,k_period x]
  exact congrArg (fun f => fderiv ℝ f 0) a

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.restZ_derivative
#print axioms MigrationGeometry.Carrier.Modulation.Scale.first_column
#print axioms MigrationGeometry.Carrier.Modulation.Scale.jacZ_period
