import Migration.Carrier.FieldPaths

/-! # Exact differential of the weighted normal operator on geometric variations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {X H : ℝ → ℝ → ℂ} {τ x : ℝ}

def linear (X H : ℝ → ℝ → ℂ) (τ x : ℝ) :=
  jac x (fields X τ x) (fields H τ x)

theorem jac_path (x : ℝ) {p : Fields} (u : p.1 ≠ 0) (q : Fields) :
    HasDerivAt (fun s : ℝ => law x (p+s • q)) (jac x p q) 0 := by
  have l : HasDerivAt (fun s : ℝ => p+s • q) q 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const q).const_add p)
  have f : HasFDerivAt (law x) (jac x p) (p+(0:ℝ) • q) := by
    simpa using law_d u x
  exact f.comp_hasDerivAt 0 l

theorem weighted_d (d : ContDiff ℝ ∞ (X τ)) (b : ContDiff ℝ ∞ (H τ))
    (v : DifferentiableAt ℝ (fun t => X t x) τ)
    (w : DifferentiableAt ℝ (fun t => H t x) τ)
    (u : frame (X τ) x ≠ 0) :
    HasDerivAt (fun s => weighted (perturb X H s) τ x) (linear X H τ x) 0 := by
  apply (jac_path x (p := fields X τ x) u (fields H τ x)).congr_of_eventuallyEq
  have l : ∀ᶠ s in 𝓝 (0:ℝ), path (frame (X τ) x) (frame (H τ) x) s ≠ 0 :=
    (path_d _ _ _).continuousAt.eventually_ne (by rwa [path_zero])
  filter_upwards [l] with s hs
  have j : frame (perturb X H s τ) x ≠ 0 := by
    unfold perturb
    rw [vary_frame d b]
    exact hs
  rw [weighted_law (X := perturb X H s) (τ := τ) (curve_smooth d b s) j,fields_affine d b v w]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.jac_path
#print axioms MigrationGeometry.Carrier.Modulation.weighted_d
