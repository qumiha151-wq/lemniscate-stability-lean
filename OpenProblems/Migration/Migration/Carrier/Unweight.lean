import Migration.Carrier.WeightGap

/-! # Differentiate the divisor at a nonstationary base curve -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {X H : ℝ → ℝ → ℂ} {τ x : ℝ}

theorem speed_path (d : ContDiff ℝ ∞ (X τ)) (b : ContDiff ℝ ∞ (H τ))
    (u : frame (X τ) x ≠ 0) :
    HasDerivAt (fun s => Flow.speed (perturb X H s τ) x)
      ((frame (H τ) x / frame (X τ) x).re * Flow.speed (X τ) x) 0 := by
  have w : (fun s => frame (perturb X H s τ) x) = path (frame (X τ) x) (frame (H τ) x) := by
    funext s
    unfold perturb
    rw [vary_frame d b,varyCurve]
  let z := frame (X τ) x
  let a := frame (H τ) x
  have l : path z a 0 ≠ 0 := by rwa [path_zero]
  have j := norm_rate (q := a/z)
    ((path_d z a 0).congr_deriv (by rw [path_zero,div_mul_cancel₀ _ u])) l
  rw [path_zero] at j
  simp only [frame_norm,congrFun w]
  exact j

theorem unweight_d (d : ContDiff ℝ ∞ (X τ)) (b : ContDiff ℝ ∞ (H τ))
    (v : DifferentiableAt ℝ (fun t => X t x) τ) (w : DifferentiableAt ℝ (fun t => H t x) τ)
    (u : frame (X τ) x ≠ 0) {r : ℝ} (l : r ≠ 0) :
    HasDerivAt (fun s => normalDefect (perturb X H s) τ x / r)
      ((‖frame (X τ) x‖^3*r)⁻¹ * linear X H τ x -
        3*(normalDefect X τ x/r)*(frame (H τ) x / frame (X τ) x).re) 0 := by
  have a : perturb X H 0 = X := by
    funext t y
    exact path_zero _ _
  have g := (speed_path d b u).pow 3
  have m := weighted_d d b v w u
  have p : Flow.speed (perturb X H 0 τ) x ^3 ≠ 0 := by
    rw [a,frame_norm]
    exact pow_ne_zero 3 (norm_ne_zero_iff.mpr u)
  have y := (m.div g p).div_const r
  apply (y.congr_of_eventuallyEq ?_).congr_deriv
  · simp only [Pi.pow_apply,a,weighted,Nat.cast_ofNat,Nat.reduceSubDiff,frame_norm]
    have s := norm_pos_iff.mpr u
    field_simp
  filter_upwards [g.continuousAt.eventually_ne p] with s hs
  change _ = weighted (perturb X H s) τ x / (Flow.speed (perturb X H s τ) x ^3) / r
  change Flow.speed (perturb X H s τ) x ^3 ≠ 0 at hs
  rw [weighted,mul_div_cancel_left₀ _ hs]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.speed_path
#print axioms MigrationGeometry.Carrier.Modulation.unweight_d
