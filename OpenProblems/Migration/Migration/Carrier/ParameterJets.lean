import Migration.Carrier.UniformCoefficient

/-! # Smooth dependence of all derivatives with a frozen parameter -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem partial_smooth {f : D → E → F} {p : D × E}
    (d : ContDiffAt ℝ ∞ (Function.uncurry f) p) :
    ContDiffAt ℝ ∞ (fun w : D × E => fderiv ℝ (f w.1) w.2) p := by
  have l : ContDiffAt ℝ ∞ (Function.uncurry (fun w : D × E => f w.1)) (p,p.2) :=
    d.comp (f := fun z : (D × E) × E => (z.1.1,z.2)) (p,p.2)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact l.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)

theorem jets_smooth {f : D → E → F} {p : D × E}
    (d : ContDiffAt ℝ ∞ (Function.uncurry f) p) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun w : D × E => iteratedFDeriv ℝ k (f w.1) w.2) p := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.contDiffAt.comp p d
  | succ k ih =>
    have r := partial_smooth (f := fun t => iteratedFDeriv ℝ k (f t)) ih
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F).symm.contDiff.contDiffAt.comp p r

theorem parameter_bound {f : D → E → F} {K : Set (D × E)} (c : IsCompact K)
    (d : ∀ p ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) p) (k : ℕ) :
    ∃ C : ℝ, ∀ p ∈ K, ‖iteratedFDeriv ℝ k (f p.1) p.2‖ ≤ C :=
  c.exists_bound_of_continuousOn fun p h =>
    (jets_smooth (d p h) k).continuousAt.continuousWithinAt

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.partial_smooth
#print axioms MigrationGeometry.Carrier.Modulation.jets_smooth
#print axioms MigrationGeometry.Carrier.Modulation.parameter_bound
