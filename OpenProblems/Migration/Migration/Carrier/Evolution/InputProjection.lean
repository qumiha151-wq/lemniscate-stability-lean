import Migration.Carrier.Evolution.JacobiEvolution

/-! # Separate the two periodic translations at input without changing the other channels -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
namespace Frozen
variable {ξ : ℝ} {j k : ℕ} (D : JacobiBasis ξ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℤ → ℤ → E}

def resolve (f : ℤ → ℤ → E) (n : ℤ) := mask D.μ (analyze ξ D.F (f n))

def project (f : ℤ → ℤ → E) := restore D (resolve D f)

theorem resolve_zero (f : ℤ → ℤ → E) {i : D.I} (u : D.μ i = 0) :
    Function.swap (resolve D f) i = 0 := by
  funext n
  simp [Function.swap,resolve,mask,u]

theorem periodic_project (D : JacobiBasis 0) (f : ℤ → ℤ → E) :
    project D f = fun n => project0 D (f n) := rfl

variable [CompleteSpace E]

theorem resolve_bound (p : |ξ| ≤ 1) (s : Mixed wt k wt j f) :
    Mixed wt k (eig ∘ D.μ) j (resolve D f) ∧
    mixedNorm wt k (eig ∘ D.μ) j (resolve D f) ≤
      2 * cellCost jacU jacV j * mixedNorm wt k wt j f := by
  apply s.bound (fun i => (wt_pos i).le) (fun i => (eig_pos (D.μ i)).le)
  intro n e
  obtain ⟨t,v⟩ := (D.system.analysis p e).2
  obtain ⟨u,l⟩ := mask_bound (μ := D.μ) (fun i => (eig_pos (D.μ i)).le) t
  exact ⟨u,l.trans v⟩

theorem project_twice (p : |ξ| ≤ 1) (s : Mixed wt k wt j f) :
    project D (project D f) = project D f := by
  have t := (resolve_bound D p s).1
  funext n
  have u := D.analyze_synth p (t.row n)
  simp only [project,restore,resolve] at u ⊢
  rw [u,mask_twice]

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.resolve_zero
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.periodic_project
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.resolve_bound
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.project_twice
