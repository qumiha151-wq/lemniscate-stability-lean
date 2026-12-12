import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Finset.Lattice.Fold

/-! A summable majorant controls every finite part of the high-frequency
tail, uniformly in time. No ordering of the finite subset is required. -/

open Set
namespace LengthGrowth.RotatingFront.Rows.Join

theorem mode_uniform {E : ℕ → ℝ → ℝ} {B : ℕ → ℝ} {s T : ℝ}
    (hB : Summable B) (hE : ∀ i, Continuous (E i))
    (hj : ∀ i, ∀ t ∈ Icc s T, |E i t| ≤ B i) :
    ContinuousOn (fun t => ∑' i, E i t) (Icc s T) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ I : Finset ℕ, (∀ i ∈ I, n ≤ i) →
        ∀ t ∈ Icc s T, |∑ i ∈ I, E i t| ≤ ε := by
  refine ⟨continuousOn_tsum (fun i => (hE i).continuousOn) hB ?_,?_⟩
  · simpa only [Real.norm_eq_abs] using hj
  intro ε hε
  obtain ⟨J,hJ⟩ := summable_iff_vanishing_norm.mp hB ε hε
  refine ⟨J.sup id + 1,fun I hI t ht => ?_⟩
  have disj : Disjoint I J := Finset.disjoint_left.mpr fun i hi hj' =>
    (Nat.not_lt_of_le (show i ≤ J.sup id from Finset.le_sup (f := id) hj')) (hI i hi)
  have hs := hJ I disj
  rw [Real.norm_eq_abs] at hs
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hj i t ht).trans ((le_abs_self _).trans hs.le))

#print axioms mode_uniform

end LengthGrowth.RotatingFront.Rows.Join
