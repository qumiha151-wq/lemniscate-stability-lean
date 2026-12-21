import PenalizedMigration.Carrier.InverseTiming

/-! # A uniform comparison along fibres of equal physical time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}

/-- Compactness suffices even when the time changes are not differentiated
with respect to the perturbation parameter. -/
theorem compact_comparison {K : Type} [TopologicalSpace K] [CompactSpace K]
    {F G : ℝ × K → ℝ} {X Y : ℝ × K → ℂ} (c : Continuous F) (d : Continuous G)
    (u : Continuous X) (v : Continuous Y)
    (e : ∀ x : K, F (0,x) = G (0,x) → X (0,x) = Y (0,x)) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ x : K, F (a,x) = G (a,x) → dist (X (a,x)) (Y (a,x)) < ε := by
  let S := {z | F z ≠ G z} ∪ {z | dist (X z) (Y z) < ε}
  have o : IsOpen S := (isOpen_ne_fun c d).union (isOpen_lt (u.dist v) continuous_const)
  have sub : ({0} : Set ℝ) ×ˢ (univ : Set K) ⊆ S := by
    rintro ⟨a,x⟩ ⟨ha,_⟩
    obtain rfl : a = (0:ℝ) := ha
    by_cases j : F (0,x) = G (0,x)
    · exact Or.inr (show dist (X (0,x)) (Y (0,x)) < ε by rwa [e x j,dist_self])
    exact Or.inl j
  obtain ⟨U,V,w,_,i,j,k⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ o sub
  filter_upwards [w.mem_nhds (i (mem_singleton _))] with a l
  intro x f
  exact (k (show (a,x) ∈ U ×ˢ V from ⟨l,j (mem_univ x)⟩)).resolve_left (fun z => z f)

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.compact_comparison
