import Migration.Carrier.LowSymbol

/-! # The physical principal operator specializes to the projected slow linearization -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Horizontal
variable {z : ℂ}

theorem slow_scale (e : ℝ) (z a h j w : ℂ) :
    slowOp e z a ((e:ℂ)*h) ((e:ℂ)^2*j) (((clockFactor*e^2:ℝ):ℂ)*w) =
      ((clockFactor*e^2:ℝ):ℂ)*linearPhase z a h j w := by
  simp only [slowOp,linearPhase,rateD,phaseRate,map_mul,map_div₀,map_pow,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem symbol_slow (u : z ≠ 0) (x e : ℝ) (a h j w : ℂ) :
    symbol e x z a ((e:ℂ)*h) ((e:ℂ)^2*j) (((clockFactor*e^2:ℝ):ℂ)*w) =
      ‖z‖^4 * translation e z a h j w x := by
  rw [symbol,slow_scale,weight_act u,transverse_scale,mul_div_assoc,translation_point]

theorem principal_projection (u : z ≠ 0) (e : ℝ) (a h j w : ℂ) :
    meanN (fun x => symbol e x z a h j w / ‖z‖^4) =
      mass (slowOp e z a h j w/z) := by
  have m (x : ℝ) : symbol e x z a h j w / ‖z‖^4 = transverse x (slowOp e z a h j w/z) := by
    rw [symbol,weight_act u,transverse_scale,mul_div_cancel_left₀ _
      (pow_ne_zero 4 (norm_ne_zero_iff.mpr u))]
  simp only [m]
  exact mean_transverse _

end Horizontal

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.slow_scale
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.symbol_slow
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.principal_projection
