import Migration.Carrier.CellCoefficient

/-! # One step range controls the inverse speed and the coefficient at every order -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ : ℝ}

theorem compact_box (c : IsCompact J) : IsCompact (box J) :=
  isCompact_Icc.prod (c.prod isCompact_Icc)

theorem factor_zero (Y : ℝ → ℝ → ℂ) (x t a : ℝ) : factor Y (0,x,t,a) = da Y t a := by
  change da Y t a + ((0:ℝ):ℂ)^2 * _ = _
  simp

structure Control (Y : ℝ → ℝ → ℂ) (J : Set ℝ) (δ : ℝ) : Prop where
  base : RegularOn Y J
  pos : 0 < δ
  nz : ∀ p ∈ slab J δ, factor Y p ≠ 0
  inverse : BoundedJets (slab J δ) (fun p => (factor Y p)⁻¹)
  amplitude : BoundedJets (slab J δ) (factor Y)
  remainder : BoundedJets (slab J δ) (profile Y)

theorem RegularOn.control (d : RegularOn Y J) (c : IsCompact J) :
    ∃ δ : ℝ, Control Y J δ := by
  obtain ⟨δ,hδ,h⟩ := open_slab (S := {p | factor Y p ≠ 0}) (compact_box c) (by
    rintro ⟨x,t,a⟩ ⟨_,ht,_⟩
    apply (d.factor_smooth (p := (0,x,t,a)) ht).continuousAt.eventually_ne
    rw [factor_zero]
    exact d.regular t ht a)
  have k : IsCompact (slab J δ) := isCompact_Icc.prod (compact_box c)
  refine ⟨δ,d,hδ,fun _ hp => h hp, compact_jets k ?_,compact_jets k ?_,compact_jets k ?_⟩
  · exact fun p hp => (d.factor_smooth (p := p) hp.2.2.1).inv (h hp)
  · exact fun p hp => d.factor_smooth hp.2.2.1
  · exact fun p hp => d.profile_smooth hp.2.2.1 (h hp)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.factor_zero
#print axioms MigrationGeometry.Carrier.Modulation.RegularOn.control
