import Migration.Carrier.FluxDifferential

/-! # The projected balance and the phase residual vanish under exactly the same condition -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {z : ℂ}

theorem projected_law (u : z ≠ 0) (a v : ℂ) :
    (‖z‖:ℂ)*z*meanN (headTerm z a v) =
      ((clockFactor*drift:ℝ):ℂ)*movingMass z v + fluxD z a := by
  rw [head_mean,sub_div,mass_sub,flux_mass u,clockFactor,div_mul_cancel₀ _ drift_pos.ne']
  unfold movingMass
  ring

theorem projected_stress {Z : ℝ → ℂ} {x : ℝ} {a : ℂ}
    (d : HasDerivAt Z a x) (u : Z x ≠ 0) (v : ℂ) :
    (‖Z x‖:ℂ)*Z x*meanN (headTerm (Z x) a v) =
      ((clockFactor*drift:ℝ):ℂ)*movingMass (Z x) v +
        deriv (fun r => stressFlux (Z r)) x := by
  rw [(flux_d d u).deriv,projected_law u]

theorem mass_zero (v : ℂ) : mass v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have r := congrArg Complex.re h
    have i := congrArg Complex.im h
    simp [mass] at r i
    exact Complex.ext r i
  · rintro rfl
    apply Complex.ext <;> simp [mass]

theorem vanishing_mean (u : z ≠ 0) (a v : ℂ) :
    meanN (headTerm z a v) = 0 ↔ v = phaseRate z a := by
  have w := Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num : (0:ℝ)<3) stress_pos).ne'
  rw [head_mean,mul_eq_zero,or_iff_right w,mass_zero,div_eq_zero_iff,or_iff_left u,sub_eq_zero]

theorem head_zero (z a : ℂ) : headTerm z a (phaseRate z a) = 0 := by
  funext x
  simp [headTerm,transverse]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.projected_law
#print axioms MigrationGeometry.Carrier.Modulation.projected_stress
#print axioms MigrationGeometry.Carrier.Modulation.mass_zero
#print axioms MigrationGeometry.Carrier.Modulation.vanishing_mean
#print axioms MigrationGeometry.Carrier.Modulation.head_zero
