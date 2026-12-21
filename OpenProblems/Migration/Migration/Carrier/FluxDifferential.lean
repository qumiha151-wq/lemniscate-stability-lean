import Migration.Carrier.PhaseMass

/-! # Differentiate the averaged stress and identify the moving mass with no angle lift -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {z a v : ℝ → ℂ} {s : ℝ} {h j w : ℂ}

def movingMass (z v : ℂ) := (‖z‖:ℂ)*z*mass (v/z)

def stressFlux (z : ℂ) := (stress:ℂ)*z/(‖z‖:ℂ)^3

def fluxD (z a : ℂ) := stressFlux z * (a/z - 3*((a/z).re:ℂ))

theorem flux_d (d : HasDerivAt z h s) (u : z s ≠ 0) :
    HasDerivAt (fun r => stressFlux (z r)) (fluxD (z s) h) s := by
  have p := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr u)
  have l := norm_rate (q := h / z s) (d.congr_deriv (div_mul_cancel₀ h u).symm) u
  apply ((d.const_mul (stress:ℂ)).div (l.ofReal_comp.pow 3) (pow_ne_zero _ p)).congr_deriv
  simp only [fluxD,stressFlux,Complex.ofReal_mul,Pi.pow_apply]
  norm_num
  field_simp

theorem mass_conj (w : ℂ) : w - 3*(w.re:ℂ) = -3*mass (conj w) := by
  apply Complex.ext <;> simp [mass] <;> ring

theorem flux_mass {Z : ℂ} (u : Z ≠ 0) (A : ℂ) :
    fluxD Z A = -((3*stress:ℝ):ℂ) * movingMass Z (phaseRate Z A) := by
  have p := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr u)
  rw [fluxD,mass_conj,movingMass,quotient_rate u,div_eq_inv_mul (conj (A/Z)),← Complex.ofReal_inv,
    mass_scale,Complex.ofReal_inv,Complex.ofReal_pow,stressFlux,Complex.ofReal_mul]
  norm_num
  field_simp

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.flux_d
#print axioms MigrationGeometry.Carrier.Modulation.mass_conj
#print axioms MigrationGeometry.Carrier.Modulation.flux_mass
