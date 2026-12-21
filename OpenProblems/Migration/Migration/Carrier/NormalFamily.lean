import Migration.Carrier.NormalJacobi

/-! # Evaluate the geometric fields of a frozen wave and a time-varying normal graph -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable {z : ℂ} {V : ℝ → Jet} {w τ x : ℝ}

def base (z : ℂ) (_τ x : ℝ) := z * wave x

def graph (z : ℂ) (V : ℝ → Jet) (τ x : ℝ) := z * N x * ((V τ).v x:ℂ)

theorem base_frame (z : ℂ) (τ : ℝ) : frame (base z τ) = fun _ => z := by
  apply frame_eq
  exact funext fun x => ((wave_d x).const_mul z).deriv

theorem base_fields (z : ℂ) (τ x : ℝ) : fields (base z) τ x = frozen z := by
  simp [fields,base_frame,dt,frozen,show (fun s => base z s x) = fun _ => z*wave x from rfl]

theorem graph_fields (d : HasDerivAt (fun s => (V s).v x) w τ) (z : ℂ) :
    fields (graph z V) τ x = input (V τ) x z w := by
  have b : frame (graph z V τ) = fun y => z*ratio (V τ) y := funext fun y => rep _ y _
  have b₁ : deriv (fun y => z*ratio (V τ) y) = fun y => z*one (V τ) y :=
    funext fun y => ((ratio_d _ y).const_mul z).deriv
  have b₂ : deriv (fun y => z*one (V τ) y) = fun y => z*two (V τ) y :=
    funext fun y => ((one_d _ y).const_mul z).deriv
  have b₃ : deriv (fun y => z*two (V τ) y) x = z*three (V τ) x := ((two_d _ x).const_mul z).deriv
  have v : dt (graph z V) τ x = z * N x * (w:ℂ) := (d.ofReal_comp.const_mul _).deriv
  simp only [fields,b,b₁,b₂,b₃,v,input]

theorem graph_smooth (c : ContDiff ℝ ∞ (V τ).v) (z : ℂ) :
    ContDiff ℝ ∞ (graph z V τ) :=
  (contDiff_const.mul (contDiff_const.mul T_smooth)).mul (Complex.ofRealCLM.contDiff.comp c)

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.base_fields
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.graph_fields
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.graph_smooth
