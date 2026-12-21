import Migration.Carrier.GraphSlice

/-! # The graph and the abstract cell have identical coordinates, energy and width -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

theorem track (q : Function.Periodic V.v (2*π)) (h : ∀ s, 0 < V.along t s) :
    (V.slice q h).Track step (fun s => (V.graph t s).re) (fun s => (V.graph t s).im) := by
  constructor
  · intro s
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (V.graph_d t s)).congr_deriv
    rw [V.tangent (h s),Complex.exp_ofReal_mul_I]
    simp [slice,-Complex.ofReal_cos,-Complex.ofReal_sin]
  · intro s
    apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (V.graph_d t s)).congr_deriv
    rw [V.tangent (h s),Complex.exp_ofReal_mul_I]
    simp [slice,-Complex.ofReal_cos,-Complex.ofReal_sin]
  · intro s
    simp [V.graph_shift q t s]
  intro s
  simp [V.graph_shift q t s]

theorem slice_energy (q : Function.Periodic V.v (2*π)) (h : ∀ s, 0 < V.along t s) :
    (V.slice q h).energy = V.bend t := by
  change (∫ s in (0:ℝ)..2*π, V.speed t s * V.K t s ^2)/2 = _
  rw [bend,V.graph_energy h,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro s _
  have p := V.speed_pos (h s)
  simp only [K,density]
  field_simp

theorem slice_span (q : Function.Periodic V.v (2*π)) (h : ∀ s, 0 < V.along t s) :
    (V.slice q h).span = width (V.angle t) := rfl

theorem graph_subcritical (n : V.Negative ground) (j : V.jump < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ h : ∀ s, 0 < V.along t s,
      (V.slice n.per h).Horizontal ∧ (V.slice n.per h).advance = step ∧
      (V.slice n.per h).span < π ∧ (V.slice n.per h).energy * step < barrier π := by
  filter_upwards [(V.regular_near n.per).filter_mono nhdsWithin_le_nhds,
    ground_below V n j] with t h a
  obtain ⟨q,e⟩ := (V.track n.per h).horizontal step_pos
  rw [← V.slice_energy n.per h] at a
  exact ⟨h,q,e,a⟩

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.track
#print axioms MigrationGeometry.Carrier.Jet.slice_energy
#print axioms MigrationGeometry.Carrier.Jet.graph_subcritical
