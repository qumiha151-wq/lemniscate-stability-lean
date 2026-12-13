import Migration.VariationReadout
import Migration.ContinuationHorizon

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes AngularReality

/-- Weighted Fourier reconstruction and time evaluation commute on every slice. -/
theorem dataAt_reconstruction {h : ℝ} (x : Spectrum h) (t : Icc (0:ℝ) h)
    {f : ℝ → ℝ} (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (eq : reconstructedAngle x t = fun y => (f y : ℂ)) :
    realData f pf sf = dataAt t x := by
  have rep : (fun y => (f y : ℂ)) = Field.field (Field.angleSpectrum x) t :=
    eq.symm.trans (funext (Field.angle_field x t)).symm
  apply Subtype.ext
  funext n
  change realData f pf sf n = dataAt t x n
  rw [realData_apply, rep, dataAt_apply]
  have c : coeff (Field.field (Field.angleSpectrum x) t) n = Field.plainSymbol n * x n t :=
    Field.coeff_field (Field.angleSpectrum x) t n
  rw [c, Complex.real_smul, ← mul_assoc, Field.plainSymbol, ← Complex.ofReal_mul,
    mul_one_div_cancel (by positivity : (1+(n:ℝ)^2) ≠ 0), Complex.ofReal_one, one_mul]

/-- In particular a real native solution supplies exactly its weighted data at restart. -/
theorem dataAt_native {h : ℝ} (hh : 0 < h) (x : Spectrum h)
    (realV : ∀ t y, (reconstructedAngle x t y).im = 0) (t : Icc (0:ℝ) h)
    {f : ℝ → ℝ} (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (eq : f = nativePhase hh x t) : realData f pf sf = dataAt t x := by
  apply dataAt_reconstruction x t pf sf
  funext y
  rw [eq, nativePhase, projIcc_of_mem hh.le t.property]
  exact Complex.ext rfl (realV t y)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.dataAt_native
