import SolitonClassification.Cycles.SquareZero

/-! # Exact collapse for cyclic chains of the finite-frequency differential equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

def Steps (p : Control) (j : ℕ) (x : ℕ → Body) :=
  ∀ i, ∃ z, sampler.Solves force3 arena j p (x i) z ∧ z 1=x (i+1)

theorem no_cycle {σ t : ℝ} (h : Sign σ) (a : 0<t) (b : t≠1)
    {x : ℕ → ℕ → Body} {p : ℕ → Control} {j : ℕ → ℕ} {k d : ℕ} (i : 0<d)
    (l : Tendsto (fun n => x n 0) atTop (𝓝 (start σ t 1)))
    (u : Tendsto p atTop (𝓝 (center (elapsedAt (2*k) t))))
    (w : Tendsto j atTop atTop)
    (c : ∀ n, Function.Periodic (x n) d)
    (e : ∀ᶠ n in atTop, Steps (p n) (j n) (x n)) :
    ∀ᶠ n in atTop, x n 1=x n 0 := by
  obtain ⟨F,v⟩ := maps h a k
  refine collapse v.1 (fixed h a v) u (ENat.tendsto_natCast_nhds_top.comp w)
    l ?_ i c (square_zero h a b v)
  intro m r
  obtain ⟨M,q⟩ := v.2
  filter_upwards [(u.prodMk_nhds r).eventually q,w.eventually (eventually_ge_atTop M),e]
    with n y z f
  obtain ⟨Z,g,o⟩ := f m
  exact o.symm.trans (y (j n) (by exact_mod_cast z) Z g)

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.no_cycle
