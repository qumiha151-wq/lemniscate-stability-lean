import Migration.Carrier.Center.TranslationRows

/-! # Two vanishing moments suffice to preserve every coefficient in the time spaces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution
variable {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℤ → E}
variable [CompleteSpace E] (D : JacobiBasis 0)

theorem Orthogonal.fixed (q : Orthogonal f) (s : OrderSum wt j f) :
    project0 D f = f := by
  have t : mask D.μ (analyze 0 D.F f) = analyze 0 D.F f := by
    funext i
    rw [mask]
    split
    · next e =>
        have p := D.eigen i
        rw [e] at p
        exact (q.vanish (zero_translation p)).tsum_eq.symm
    rfl
  rw [project0,t,D.synth_analyze (by simp) s]

def BalancedRows (x : ℤ → ℤ → E) := ∀ m, Orthogonal (x m)

theorem BalancedRows.fixed {x : ℤ → ℤ → E} {k : ℕ}
    (q : BalancedRows x) (s : Mixed wt k wt j x) : Frozen.project D x = x :=
  funext fun m => (q m).fixed D (s.row m)

theorem project_norm {x : ℤ → ℤ → E} {k : ℕ}
    (s : Mixed wt k wt j x) :
    Mixed wt k wt j (Frozen.project D x) ∧
      mixedNorm wt k wt j (Frozen.project D x) ≤
        2 * cellCost jacU jacV j ^ 2 * mixedNorm wt k wt j x :=
  s.bound (fun _ => (wt_pos _).le) (fun _ => (wt_pos _).le) (fun _ v => project0_bound D v)

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.Orthogonal.fixed
#print axioms MigrationGeometry.Carrier.Center.BalancedRows.fixed
#print axioms MigrationGeometry.Carrier.Center.project_norm
