import Migration.Carrier.NormalFamily

/-! # First variation of the original normalized normal defect equals the scaled Jacobi equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable {z : ℂ} {V : ℝ → Jet} {w τ x : ℝ}

theorem base_smooth (z : ℂ) (τ : ℝ) : ContDiff ℝ ∞ (base z τ) :=
  contDiff_const.mul wave_smooth

theorem stationary (u : z ≠ 0) (τ x : ℝ) : weighted (base z) τ x = 0 := by
  rw [weighted_law (base_smooth z τ) (by rwa [base_frame]),base_fields]
  simp [law,frozen,transverse,first,second,rest]

variable (d : HasDerivAt (fun s => (V s).v x) w τ) (u : z ≠ 0) (c : ContDiff ℝ ∞ (V τ).v)
include d u c

theorem weighted_variation :
    HasDerivAt (fun s => weighted (perturb (base z) (graph z V) s) τ x)
      (‖z‖^4*w + (V τ).J x) 0 := by
  have m := weighted_d (X := base z) (H := graph z V) (x := x) (base_smooth z τ)
    (graph_smooth c z) (differentiableAt_const _) (d.ofReal_comp.const_mul _).differentiableAt
    (by rwa [base_frame])
  rw [linear,base_fields,graph_fields d,jacobi _ _ u] at m
  exact m

theorem normalized_variation :
    HasDerivAt (fun s => normalDefect (perturb (base z) (graph z V) s) τ x / ‖z‖)
      (w + (V τ).J x / ‖z‖^4) 0 := by
  let X := perturb (base z) (graph z V)
  have a : X 0 = base z := by
    funext t y
    exact path_zero _ _
  have f : (fun s => frame (X s τ) x) = path z (frame (graph z V τ) x) := by
    funext s
    unfold X perturb
    rw [vary_frame (base_smooth z τ) (graph_smooth c z),varyCurve,base_frame]
  have h : DifferentiableAt ℝ (fun s => frame (X s τ) x) 0 := by
    rw [f]
    exact (path_d _ _ _).differentiableAt
  have j : frame (X 0 τ) x ≠ 0 := by rwa [a,base_frame]
  have b : DifferentiableAt ℝ (fun s => Flow.speed (X s τ) x ^3) 0 := by
    simp only [frame_norm]
    exact (h.norm ℝ j).pow 3
  have l : Flow.speed (X 0 τ) x ≠ 0 := by rw [frame_norm]; exact norm_ne_zero_iff.mpr j
  have y : HasDerivAt (fun s => weighted (X s) τ x) (‖z‖^4*w + (V τ).J x) 0 :=
    weighted_variation d u c
  have m := (y.div b.hasDerivAt (pow_ne_zero _ l)).div_const ‖z‖
  apply (m.congr_of_eventuallyEq ?_).congr_deriv
  · rw [a,stationary u,frame_norm,base_frame]
    have p := norm_pos_iff.mpr u
    field_simp
    ring
  filter_upwards [b.continuousAt.eventually_ne (pow_ne_zero _ l)] with s hs
  change normalDefect (X s) τ x / ‖z‖ = weighted (X s) τ x / (Flow.speed (X s τ) x ^3) / ‖z‖
  rw [weighted,mul_div_cancel_left₀ _ hs]

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.stationary
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.weighted_variation
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.normalized_variation
