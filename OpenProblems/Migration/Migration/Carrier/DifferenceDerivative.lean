import Migration.Carrier.DifferenceAlgebra

/-! # A smooth factor survives partial differentiation in the free perturbation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {e : D → ℝ} {K : Set D} {S : Set (D × E)} {f g : D → E → F}

theorem fixed_arg_smooth {p : D} (d : ContDiffAt ℝ ∞ (Function.uncurry f) (p,0)) :
    DifferentiableAt ℝ (f p) 0 := by
  have m : ContDiffAt ℝ ∞ (f p) 0 := d.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  exact m.differentiableAt (by simp)

theorem differential_smooth {p : D} (d : ContDiffAt ℝ ∞ (Function.uncurry f) (p,0)) :
    ContDiffAt ℝ ∞ (fun u => fderiv ℝ (f u) 0) p :=
  (partial_smooth d).comp (f := fun u => (u,0)) p (contDiffAt_id.prodMk contDiffAt_const)

theorem Expands.derivative (a : Expands (fun p => e p.1) S (Function.uncurry f) (Function.uncurry g))
    (h : ∀ p ∈ K, ∀ᶠ q in 𝓝 (0:E), (p,q) ∈ S) :
    Expands e K (fun p => fderiv ℝ (f p) 0) (fun p => fderiv ℝ (g p) 0) := by
  obtain ⟨r,b⟩ := a
  let R := Function.curry r
  refine ⟨fun p => fderiv ℝ (R p) 0,?_⟩
  intro p hp
  obtain ⟨_,d,m,n⟩ := b (p,0) (h p hp).self_of_nhds
  have w : ContDiffAt ℝ ∞ (Function.uncurry R) (p,0) := n
  refine ⟨?_,differential_smooth d,differential_smooth m,differential_smooth w⟩
  have l : f p =ᶠ[𝓝 0] fun q => g p q + e p • R p q := by
    filter_upwards [h p hp] with q hq
    exact (b (p,q) hq).1
  have v := fixed_arg_smooth w
  dsimp only
  rw [l.fderiv_eq]
  change fderiv ℝ (g p + e p • R p) 0 = _
  rw [fderiv_add (fixed_arg_smooth m) (v.const_smul _),fderiv_const_smul v]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.differential_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Expands.derivative
