import Migration.Carrier.PhaseLinear.RegularTangent

/-! # The common parabolic speed of both principal directions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

namespace Tangent
variable (D : Tangent)

def c (p : ℝ × ℝ) : ℝ := (‖D.Z.fn p‖^4)⁻¹

theorem c_at (t x : ℝ) : D.c (t,x) = (‖D.Z.atTime t x‖^4)⁻¹ := rfl

theorem c_pos (p : ℝ × ℝ) : 0 < D.c p :=
  inv_pos.mpr (pow_pos (norm_pos_iff.mpr (D.nonzero p)) _)

theorem rate (a b : ℝ) : ∃ d, Rate D.c a b d := by
  obtain ⟨K,s,w⟩ := D.Z.bound a b
  have k : 0 < K+1 := by positivity
  refine ⟨((K+1)^4)⁻¹/2,⟨?_,?_,by positivity,?_⟩⟩
  · exact ((D.Z.reg.smooth.norm ℂ D.nonzero).pow 4).inv
      (fun p => pow_ne_zero 4 (norm_ne_zero_iff.mpr (D.nonzero p)))
  · intro t x
    unfold c
    rw [D.Z.reg.period]
  intro t h x
  rw [c_at,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos (norm_pos_iff.mpr (D.nz t x)) 4)
    (pow_le_pow_left₀ (norm_nonneg _) ((w t h x).trans (le_add_of_nonneg_right zero_le_one)) _)

theorem Fits.speed {D : Tangent} (v : D.Fits Y a b) (h : t ∈ Icc a b) (e x y : ℝ) :
    D.c (t,x) = Modulation.speedPower Y (e,y,t,x) := by
  rw [c_at,v t h]
  rfl

end Tangent

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.rate
#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.Fits.speed
