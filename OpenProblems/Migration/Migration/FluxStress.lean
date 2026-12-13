import Migration.LocalFinal

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
open PhysicalModes GeometricRate
set_option backward.isDefEq.respectTransparency false

/-- The Fourier and interval primitives are normalized by the same mean.
The constant half turn disappears from both derivatives of the angle. -/
theorem prim_exact (F : Series) (y : ℝ) {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f)
    (hf : ∀ x, f x = realVal F y x + Real.pi) (x : ℝ) (hx : x ∈ Icc 0 period) :
    realVal (prim (coeffH 1 F)) y x = integralStress f x - average (integralStress f) := by
  have d : deriv f = realVal (dx F) y := by
    rw [funext hf]
    exact funext fun t => ((real_dx F y t).add_const Real.pi).deriv
  have dd : deriv (deriv f) = realVal (dx (dx F)) y := by
    rw [d]
    exact funext fun t => (real_dx (dx F) y t).deriv
  have he (t : ℝ) : stress f t = realVal (coeffH 1 F) y t := by
    rw [stress,stress_eq,trialH,one_mul,show 2 = 1+1 by rfl,iteratedDeriv_succ,
      iteratedDeriv_one,dd,d]
  have p := val_primitive (coeffH 1 F) y
  have e := local_scalarU (K:=realVal (prim (coeffH 1 F)) y)
    (S:=1) (e:=0) (δ:=0) (P:=fun t => iteratedDeriv 1 f t * iteratedDeriv 2 f t)
    sf (real_cont (coeffH 1 F) y) (fun t _ => by simp [he t])
    (fun t _ => by simp) p.1 (fun t _ => p.2 t) x hx
  simp only [scalarU,tangentRate,one_mul,mul_zero,add_zero,abs_nonpos_iff] at e
  linarith only [e]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.prim_exact
