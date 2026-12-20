import SolitonClassification.Transverse.InnerState

/-! # Uniform control of the incoming states on the microscopic scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open GlobalSupport

structure Tiny (a : Phase) : Prop where
  k : |a 0| ≤ 1/1000
  v : |a 1| ≤ 1/1000
  f : |a 2| ≤ 1/1000
  g : a 3 ∈ Icc (1/2) 2

theorem tiny_closed {a : ℕ → Phase} {b : Phase} (r : Tendsto a atTop (𝓝 b))
    (j : ∀ᶠ n in atTop, Tiny (a n)) : Tiny b := by
  have t := tendsto_pi_nhds.mp r
  exact ⟨le_of_tendsto (t 0).abs (j.mono fun _ h => h.k),
    le_of_tendsto (t 1).abs (j.mono fun _ h => h.v),
    le_of_tendsto (t 2).abs (j.mono fun _ h => h.f),
    isClosed_Icc.mem_of_tendsto (t 3) (j.mono fun _ h => h.g)⟩

theorem Jet.small_parts {v : Jet} (k : v.Within) :
    |v.a| ≤ 1/1000 ∧ |v.b| ≤ 1/1000 ∧ |v.c| ≤ 1/1000 ∧ |v.d| ≤ 1/1000 := by
  have g (x : ℝ) (j : x^2 ≤ v.W) : |x| ≤ 1/1000 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    exact (j.trans k).trans (by norm_num)
  exact ⟨g _ (v.parts.1.trans v.EW),g _ (v.parts.2.1.trans v.EW),
    g _ (v.parts.2.2.trans v.EW),g _ (le_add_of_nonneg_left v.E0)⟩

theorem scale_order {r R y : ℝ} (u : 0 < r) (v : r ≤ R) (n : ℕ)
    (k : |y/r^n| ≤ 1/1000) : |y/R^n| ≤ 1/1000 := by
  rw [abs_div,abs_of_pos (pow_pos u n)] at k
  rw [abs_div,abs_of_pos (pow_pos (u.trans_le v) n)]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos u _) (pow_le_pow_left₀ u.le v _)).trans k

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Jet.small_parts
#print axioms ClosedSimilarity.Limits.Ray.tiny_closed
