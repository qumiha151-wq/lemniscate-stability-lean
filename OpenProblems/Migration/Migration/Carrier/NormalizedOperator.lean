import Migration.Carrier.WeightCorrection

/-! # Return to the normal equation with its original fixed slow divisor -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

def original (Y : ℝ → ℝ → ℂ) (p : CellPoint) : Fields →L[ℝ] ℝ :=
  (‖(sample Y p).z‖^4)⁻¹ • jac p.2.1 (expanded Y p) + p.1^2 • adjustment Y p

variable (h : Control Y J δ) (r : Cyclic Y)
include h r

theorem Control.original_eq {p : CellPoint} (hp : p ∈ region J δ) (a : Fields) :
    original Y p a =
      (‖factor Y p‖^3*‖(sample Y p).z‖)⁻¹ * jac p.2.1 (expanded Y p) a -
      3 * (p.1^2 * profile Y p) * (a.1 / factor Y p).re := by
  have u : (sample Y p).z ≠ 0 := h.base.regular _ hp.2 _
  have v := h.full r hp
  rw [original,add_apply,smul_apply,smul_apply,h.adjust_apply r hp,adjust,smul_eq_mul,
    smul_eq_mul,factor,Scale.inverse_gap (D := sample Y p) (e := p.1) u v]
  ring

theorem Control.normalized_d (g : Follows Y J) (he : e ∈ Icc (-δ) δ) (b : e ≠ 0)
    (ht : slowTime e τ ∈ J) {H : ℝ → ℝ → ℂ} (d : ContDiff ℝ ∞ (H τ))
    (w : DifferentiableAt ℝ (fun t => H t x) τ) :
    HasDerivAt (fun s => normalDefect (perturb (track Y e) H s) τ x /
        ‖da Y (slowTime e τ) (e*x)‖)
      (original Y (e,x,slowTime e τ,e*x) (fields H τ x)) 0 := by
  let q := (e,x,slowTime e τ,e*x)
  have hp : q ∈ region J δ := ⟨he,ht⟩
  have z : frame (track Y e τ) x = factor Y q :=
    congrArg Prod.fst (h.base.track_fields g b ht x)
  have v := h.base.track_smooth ht
  have a := unweight_d (X := track Y e) (smooth_slice v) d
    (time_slice (v x)).differentiableAt w (z ▸ h.full r hp)
    (norm_ne_zero_iff.mpr (h.base.regular _ ht (e*x)))
  rw [linear,h.base.track_fields g b ht,z,h.identity r g he b ht x] at a
  rw [h.original_eq r hp]
  exact a

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Control.original_eq
#print axioms MigrationGeometry.Carrier.Modulation.Control.normalized_d
