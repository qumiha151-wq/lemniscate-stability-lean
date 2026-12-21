import Migration.Carrier.DensityContinuity

/-! # Differentiating the geometric bending energy through second order -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

def bend (t : ℝ) := curveEnergy (V.graph t) (V.angle t)
def bend1 (t : ℝ) := ∫ s in (0:ℝ)..2*π, V.density1 t s

theorem bend_d (a : ∀ᶠ x in 𝓝 t, ∀ s, 0 < V.along x s) :
    HasDerivAt V.bend (V.bend1 t) t := by
  have j : HasDerivAt (fun x => ∫ s in (0:ℝ)..2*π, V.density x s) (V.bend1 t) t := by
    apply cell_integral_d (G := V.density1)
    filter_upwards [a] with x b s
    obtain ⟨i,u,_⟩ := V.density_cont (b s)
    exact ⟨i,u,V.density_t (b s)⟩
  exact j.congr_of_eventuallyEq (a.mono fun _ q => V.graph_energy q)

theorem bend1_d (a : ∀ᶠ x in 𝓝 t, ∀ s, 0 < V.along x s) :
    HasDerivAt V.bend1 (∫ s in (0:ℝ)..2*π, V.density2 t s) t := by
  apply cell_integral_d (G := V.density2)
  filter_upwards [a] with x b s
  obtain ⟨_,i,u⟩ := V.density_cont (b s)
  exact ⟨i,u,V.density1_t (b s)⟩

theorem bend_second (h : Function.Periodic V.v (2*π)) :
    HasDerivAt (deriv V.bend) (∫ s in (0:ℝ)..2*π, V.density2 0 s) 0 := by
  have q := V.regular_near h
  exact (V.bend1_d q).congr_of_eventuallyEq
    (q.eventually_nhds.mono fun _ a => (V.bend_d a).deriv)

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.bend_d
#print axioms MigrationGeometry.Carrier.Jet.bend_second
