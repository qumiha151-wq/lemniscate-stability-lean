import SolitonClassification.Counting.ParameterChart

/-! # Index a half-open period without losing or duplicating endpoints -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

theorem divide_period {a w x : ℝ} {n : ℕ} (v : 0<w)
    (h : x∈Ico a (a+n*w)) :
    ∃ j : Fin n, x∈Ico (a+(j:ℕ)*w) (a+(j:ℕ)*w+w) := by
  let r := (x-a)/w
  have i : 0≤r := div_nonneg (sub_nonneg.mpr h.1) v.le
  have j : r<n := (div_lt_iff₀ v).mpr (by linarith [h.2])
  have k : ⌊r⌋₊<n := by exact_mod_cast ((Nat.floor_le i).trans_lt j)
  have p : (⌊r⌋₊:ℝ)*w ≤ x-a := (le_div_iff₀ v).mp (Nat.floor_le i)
  have q : x-a<((⌊r⌋₊:ℝ)+1)*w := (div_lt_iff₀ v).mp (Nat.lt_floor_add_one r)
  refine ⟨⟨⌊r⌋₊,k⟩,?_,?_⟩ <;> dsimp only <;> linarith

theorem lattice_index {n : ℕ} {x a w : ℝ} (p : 0<w)
    {i j : Fin n} (h : x∈Ico (a+(i:ℕ)*w) (a+(i:ℕ)*w+w))
    (k : x∈Ico (a+(j:ℕ)*w) (a+(j:ℕ)*w+w)) : i=j := by
  have f (u v : Fin n) (s : a+(v:ℕ)*w≤x) (t : x<a+(u:ℕ)*w+w) : (v:ℕ)≤u := by
    by_contra! e
    have q : ((u:ℕ):ℝ)+1≤(v:ℕ) := by exact_mod_cast e
    linarith [mul_le_mul_of_nonneg_right q p.le]
  exact Fin.ext (le_antisymm (f j i h.1 k.2) (f i j k.1 h.2))

theorem lattice_subset {n : ℕ} (j : Fin n) (a : ℝ) {w : ℝ} (u : 0<w) :
    Ico (a+(j:ℕ)*w) (a+(j:ℕ)*w+w) ⊆ Ico a (a+n*w) := by
  have i : ((j:ℕ):ℝ)+1≤(n:ℝ) := by exact_mod_cast j.isLt
  exact Ico_subset_Ico (le_add_of_nonneg_right (by positivity)) (by
    linarith [mul_le_mul_of_nonneg_right i u.le])

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.divide_period
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.lattice_index
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.lattice_subset
