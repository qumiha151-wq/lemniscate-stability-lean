import Migration.Carrier.Frequency.BasisReturn

/-! # Analysis and synthesis are mutual inverses on weighted absolute sums -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {u v : ℝ → ℂ} {ξ : ℝ} {k : ℕ}
namespace CellBasis
variable (B : CellBasis u v ξ)

theorem analyze_synth (h : |ξ| ≤ 1) {x : B.I → E} (s : OrderSum (eig ∘ B.μ) k x) :
    analyze ξ B.F (synth ξ B.F x) = x := by
  have a := (B.system.estimates h k).1
  unfold cellArray at a
  simp only [B.mode] at a
  funext i
  simp only [analyze,synth,B.mode,inner_conj_symm]
  exact round_trip a s i

theorem synth_analyze (h : |ξ| ≤ 1) {y : ℤ → E} (s : OrderSum wt k y) :
    synth ξ B.F (analyze ξ B.F y) = y := by
  have a := (B.system.estimates h k).2
  simp only [cellArray,B.mode,norm_inner_symm (modes _)] at a
  funext n
  simp only [analyze,synth,B.mode,inner_conj_symm]
  exact round_trip a s n

end CellBasis

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.CellBasis.analyze_synth
#print axioms MigrationGeometry.Carrier.Frequency.CellBasis.synth_analyze
