import Migration.VariationShift
import Migration.VariationTrace

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes AngularReality

theorem shiftData_zero (d : Data) : shiftData 0 d = d := by
  apply Subtype.ext
  funext n
  change shiftData 0 d n = d n
  simp [shiftData_apply, Field.wave]

/-- Translating the spatial origin of a real angle acts on its weighted
Fourier coefficients by exactly the diagonal unitary multiplier. -/
theorem realData_shift {f g : ℝ → ℝ} (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (pg : Function.Periodic g period) (sg : ContDiff ℝ ∞ g)
    (a : ℝ) (eq : ∀ x, g x = f (x+a)) : shiftData a (realData f pf sf) = realData g pg sg := by
  let t : Icc (0:ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have initial (d : Data) : dataAt t (heat 1 d) = d := by
    apply Subtype.ext
    funext n
    change (Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ) * d n = d n
    simp
  let u := heat 1 (realData f pf sf)
  have rep : (fun y => (f y : ℂ)) = reconstructedAngle u t := by
    apply Field.angle_of_weighted_coeff u t _ (Complex.continuous_ofReal.comp sf.continuous)
      (fun y => congrArg Complex.ofReal (pf y))
    intro n
    change dataAt t (heat 1 (realData f pf sf)) n = _
    rw [initial]
    exact realData_apply f pf sf n
  have shifted : reconstructedAngle (shiftSpectrum a u) t = fun y => (g y : ℂ) := by
    funext y
    rw [reconstructedAngle_shift, ← rep, eq]
  rw [dataAt_reconstruction _ _ pg sg shifted]
  unfold u
  rw [shift_heat, initial]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.shiftData_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.realData_shift
