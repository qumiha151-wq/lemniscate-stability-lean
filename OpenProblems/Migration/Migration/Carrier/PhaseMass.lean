import Migration.Carrier.PhaseSymbol
import Migration.Carrier.MassProjection

/-! # The leading scalar is already a translation, and its exact mean is the mass matrix -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {z : ℂ}

def mass (y : ℂ) : ℂ := ⟨2*y.re/3,y.im/3⟩

def meanN (f : ℝ → ℝ) : ℂ :=
  ⟨-moment ty f / (2*π),moment tx f / (2*π)⟩

theorem mass_sub (y v : ℂ) : mass (y-v) = mass y - mass v := by
  apply Complex.ext <;> simp [mass] <;> ring

theorem mass_scale (c : ℝ) (y : ℂ) : mass ((c:ℂ)*y) = (c:ℂ)*mass y := by
  apply Complex.ext <;> simp [mass] <;> ring

theorem transverse_translate (y : ℂ) : (fun x => transverse x y) = translate y.re y.im := by
  funext x
  simp [transverse,translate,T]
  ring

theorem mean_transverse (y : ℂ) : meanN (fun x => transverse x y) = mass y := by
  rw [transverse_translate,meanN,moment_translate ty_cont,moment_translate tx_cont,
    mass_ty,mass_tx,moment_comm tx ty,mass_cross]
  have h := Real.pi_pos
  apply Complex.ext <;> simp only [mass] <;> field_simp <;> ring

def headTerm (z a v : ℂ) (x : ℝ) :=
  transverse x (((3*stress:ℝ):ℂ)*((v-phaseRate z a)/z))

theorem head_exact (u : z ≠ 0) (a v : ℂ) (x : ℝ) :
    ‖z‖^4 * headTerm z a v x =
      transverse x (weight z * (((3*stress:ℝ):ℂ)*v) - ((3*stress:ℝ):ℂ)*conj (a/z)) := by
  rw [headTerm,← transverse_scale,mul_left_comm,← weight_act u,mul_sub,rate_eq u,
    mul_sub,mul_left_comm (weight z)]

theorem head_mean (z a v : ℂ) :
    meanN (headTerm z a v) = ((3*stress:ℝ):ℂ) * mass ((v-phaseRate z a)/z) :=
  (mean_transverse _).trans (mass_scale _ _)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.transverse_translate
#print axioms MigrationGeometry.Carrier.Modulation.mean_transverse
#print axioms MigrationGeometry.Carrier.Modulation.head_exact
#print axioms MigrationGeometry.Carrier.Modulation.head_mean
