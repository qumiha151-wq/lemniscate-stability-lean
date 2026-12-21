import Migration.Carrier.GroundState

/-! # Uniform estimates near a compact slice -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {E : Type} [TopologicalSpace E] {K : Set E} {f : E → ℝ} {g : ℝ → E → ℝ}
  {s : E} {M d : ℝ}

theorem slice {P : ℝ → E → Prop} (h : IsCompact K)
    (u : ∀ s ∈ K, ∀ᶠ z : ℝ × E in 𝓝 (0,s), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ r ∈ K, P t r := by
  let A := {z : ℝ × E | P z.1 z.2}
  have j : {(0:ℝ)} ×ˢ K ⊆ interior A := by
    rintro ⟨t,x⟩ ⟨a,b⟩
    have q : t = 0 := a
    subst t
    exact mem_interior_iff_mem_nhds.mpr (u x b)
  obtain ⟨v,w,o,_,a,b,d⟩ := generalized_tube_lemma isCompact_singleton h isOpen_interior j
  filter_upwards [o.mem_nhds (a (mem_singleton _))] with t e x r
  change (t,x) ∈ A
  exact interior_subset (d (show (t,x) ∈ v ×ˢ w from ⟨e,b r⟩))

def peak (K : Set E) (F : ℝ → E → ℝ) (t : ℝ) := sSup ((F t) '' K)

omit [TopologicalSpace E] in
theorem peak_at {F : ℝ → E → ℝ} (v : s ∈ K) (u : ∀ r ∈ K, F 0 r ≤ F 0 s) :
    peak K F 0 = F 0 s :=
  IsGreatest.csSup_eq ⟨mem_image_of_mem _ v,by rintro _ ⟨r,j,rfl⟩; exact u r j⟩

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.slice
#print axioms MigrationGeometry.Carrier.peak_at
