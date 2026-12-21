import Migration.Carrier.LiftMatrix

/-! # Close the uniform smooth coefficient estimates under composition of operator families -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {J : Set ℝ} {δ : ℝ}

theorem coefficient_mk {R : CellPoint → F} (c : IsCompact J)
    (d : ∀ p ∈ region J δ, ContDiffAt ℝ ∞ R p)
    (r : ∀ e, Repeats (fun q => R (e,q))) : Coefficient J δ R :=
  ⟨d,compact_jets (isCompact_Icc.prod (compact_box c)) (fun p hp => d p ⟨hp.1,hp.2.2.1⟩),
    fun e _ _ t _ a => (r e).fast t a,fun e _ _ t _ x => (r e).slow x t⟩

theorem Coefficient.comp {R : CellPoint → E →L[ℝ] F} {S : CellPoint → D →L[ℝ] E}
    (r : Coefficient J δ R) (s : Coefficient J δ S) (c : IsCompact J) :
    Coefficient J δ (fun p => (R p).comp (S p)) := by
  have d : ∀ p ∈ region J δ, ContDiffAt ℝ ∞ (fun y => (R y).comp (S y)) p :=
    fun p hp => (r.smooth _ hp).clm_comp (s.smooth _ hp)
  refine ⟨d,compact_jets (isCompact_Icc.prod (compact_box c)) (fun p hp => d p ⟨hp.1,hp.2.2.1⟩),?_,?_⟩
  · intro e he b t ht a x
    simp only [r.fast e he b t ht a x,s.fast e he b t ht a x]
  · intro e he b t ht x a
    simp only [r.slow e he b t ht x a,s.slow e he b t ht x a]

theorem Coefficient.add {R S : CellPoint → F} (r : Coefficient J δ R) (s : Coefficient J δ S)
    (c : IsCompact J) : Coefficient J δ (fun p => R p + S p) := by
  have d : ∀ p ∈ region J δ, ContDiffAt ℝ ∞ (fun y => R y + S y) p :=
    fun p hp => (r.smooth _ hp).add (s.smooth _ hp)
  refine ⟨d,compact_jets (isCompact_Icc.prod (compact_box c)) (fun p hp => d p ⟨hp.1,hp.2.2.1⟩),?_,?_⟩
  · intro e he b t ht a x
    simp only [r.fast e he b t ht a x,s.fast e he b t ht a x]
  · intro e he b t ht x a
    simp only [r.slow e he b t ht x a,s.slow e he b t ht x a]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.coefficient_mk
#print axioms MigrationGeometry.Carrier.Modulation.Coefficient.comp
#print axioms MigrationGeometry.Carrier.Modulation.Coefficient.add
