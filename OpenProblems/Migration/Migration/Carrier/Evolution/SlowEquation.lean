import Migration.Carrier.Evolution.SlowSolution

/-! # Recover every Fourier component of the integrated evolution equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}

theorem shifted_delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : ℤ → E)
    (n : ℤ) : HasSum (fun i => (Pi.single 0 1 : ℤ → ℂ) (n-i) • x i) (x n) := by
  apply (hasSum_ite_eq n (x n)).congr_fun
  intro i
  by_cases p : i = n
  · simp [p]
  simp [p,Pi.single_eq_of_ne (sub_ne_zero.mpr (Ne.symm p))]

namespace Rate
variable (h : Rate c A B d) (g : Clock A B a b σ)

theorem solve_evolves (ν : ℝ) {x : ℤ → Data a b} (s : OrderSum wt k x) (n : ℤ) :
    Evolves (h.solve g ν x n) (x n - (ν:ℂ) • incl a b (h.product g ν x n)) := by
  obtain ⟨j,w,_⟩ := h.responses g ν s
  exact evolves_sum (fun i => h.entry_evolves g ν (n-i) (x i)) (j n)
    ((shifted_delta x n).sub (((incl a b).hasSum (w n)).const_smul _))

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.solve_evolves
