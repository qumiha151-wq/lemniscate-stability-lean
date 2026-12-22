import Migration.Carrier.Frequency.JacobiJet

/-! # Equivalence between the cell eigen-equation and the original real Jacobi jets -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {V W : Jet} {ξ μ : ℝ}
variable {f a b c r : ℝ → ℂ}

def Chain.component (h : Chain f a b c r) (L : ℂ →L[ℝ] ℝ) : Jet where
  v := L ∘ f
  u := L ∘ a
  w := L ∘ b
  z := L ∘ c
  r := L ∘ r
  dv x := L.hasFDerivAt.comp_hasDerivAt x (h.d0 x)
  du x := L.hasFDerivAt.comp_hasDerivAt x (h.d1 x)
  dw x := L.hasFDerivAt.comp_hasDerivAt x (h.d2 x)
  dz x := L.hasFDerivAt.comp_hasDerivAt x (h.d3 x)
  cr := L.continuous.comp h.cr

theorem jet_eigen (q : Quasi (phase ξ) (Jet.value V W))
    (e : ∀ x, Jet.image V W x = μ * Jet.value V W x) :
    CellEigen jacU jacV ξ μ (Jet.value V W) := by
  have h := jet_chain V W
  exact ⟨q,_,_,_,_,_,h,fluxD_deriv h.d1,fluxD_cont (cont_der h.d1) (cont_der h.d2),
    fun x => (jet_image V W x).symm.trans (e x)⟩

theorem CellEigen.jets (e : CellEigen jacU jacV ξ μ f) :
    ∃ V W : Jet, Jet.value V W = f ∧ Quasi (phase ξ) (Jet.value V W) ∧
      ∀ x, Jet.image V W x = μ * Jet.value V W x := by
  obtain ⟨a,b,c,r,t,h,d,_,j⟩ := e.equation
  refine ⟨h.component Complex.reCLM,h.component Complex.imCLM,rfl,e.twist,fun x => ?_⟩
  rw [jet_image]
  have y : t x = fluxD a b x := (d x).unique (fluxD_deriv h.d1 x)
  have z := j x
  rw [y] at z
  exact z

theorem jacobi_iff : CellEigen jacU jacV ξ μ f ↔
    ∃ V W : Jet, Jet.value V W = f ∧ Quasi (phase ξ) (Jet.value V W) ∧
      ∀ x, Jet.image V W x = μ * Jet.value V W x := by
  refine ⟨CellEigen.jets,?_⟩
  rintro ⟨V,W,rfl,q,e⟩
  exact jet_eigen q e

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.jet_eigen
#print axioms MigrationGeometry.Carrier.Frequency.CellEigen.jets
#print axioms MigrationGeometry.Carrier.Frequency.jacobi_iff
