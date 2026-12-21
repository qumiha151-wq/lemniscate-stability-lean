import Migration.Carrier.OperatorFamilies

/-! # Differentiate in a general physical test along the full moving approximate solution -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

theorem Control.track_d (h : Control Y J δ) (r : Cyclic Y) (g : Follows Y J)
    (he : e ∈ Icc (-δ) δ) (b : e ≠ 0) (ht : slowTime e τ ∈ J)
    {H : ℝ → ℝ → ℂ} (d : ContDiff ℝ ∞ (H τ)) (w : DifferentiableAt ℝ (fun t => H t x) τ) :
    HasDerivAt (fun s => weighted (perturb (track Y e) H s) τ x)
      (jac x (expanded Y (e,x,slowTime e τ,e*x)) (fields H τ x)) 0 := by
  have j := h.base.track_smooth ht
  have z : frame (track Y e τ) x ≠ 0 := by
    have u : (fields (track Y e) τ x).1 ≠ 0 := by
      rw [h.base.track_fields g b ht]
      exact h.full r (p := (e,x,slowTime e τ,e*x)) ⟨he,ht⟩
    exact u
  have a := weighted_d (smooth_slice j) d (time_slice (j x)).differentiableAt w z
  rw [linear,h.base.track_fields g b ht] at a
  exact a

namespace Horizontal

theorem lift_d {U : ℝ → ℝ → ℂ} (d : ContDiffAt ℝ ∞ (Function.uncurry U) (τ,x)) :
    DifferentiableAt ℝ (fun t => lift U t x) τ :=
  (((time_slice d).add ((time_slice (da_smooth d)).const_mul (P x / drift))).sub
    ((time_slice (da_smooth (da_smooth d))).const_mul (Q x / drift))).differentiableAt

theorem split_exact (h : Control Y J δ) (r : Cyclic Y)
    (he : e ∈ Icc (-δ) δ) (ht : slowTime e τ ∈ J)
    {U : ℝ → ℝ → ℂ} (d : ∀ y, ContDiffAt ℝ ∞ (Function.uncurry U) (τ,y)) (x : ℝ) :
    let p := (e,x,slowTime e τ,e*x)
    jac x (expanded Y p) (fields (lift U) τ x) =
      symbol e x (sample Y p).z (sample Y p).a (da U τ x) (da (da U) τ x) (dt U τ x) +
        e^2 * sensitive Y p (da U τ x/drift) +
        jacDelta Y p (secondTime (da (da U) τ x) (dt U τ x)) +
        higher Y p (extra U τ x) := by
  intro p
  rw [lift_fields d x,map_add,h.low_identity r (p := p) ⟨he,ht⟩,higher,
    ContinuousLinearMap.comp_apply,matrix_apply]

end Horizontal

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Control.track_d
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.lift_d
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.split_exact
