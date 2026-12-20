import SolitonClassification.Cycles.DividedClock

/-! # Every common divisor forces an exact support return along a convergent sequence -/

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

variable {δ : ℝ} {N d k : ℕ} {p : ℕ → Profile} {m : ℕ → ℕ}
    (v : LongSeries δ N p (fun n => d*m n))

include v

theorem divisor_limit {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W)
    (e : Ellipse Y W) {L : ℝ} (l : Tendsto (fun n => (p n).length) atTop (𝓝 L))
    (g : ∀ n, (p n).slow.Chart) (j : 0<d) (c : d*k=2*N) :
    ∀ᶠ n in atTop, ∃ u, (p n).Runs (g n) u (m n) := by
  obtain ⟨σ,h⟩ := e.signed
  have o := a.selected_ratio e l (fun n => (p n).lap) (fun _ => closed_return _) v.long
  choose r t using fun n => near_exists (g n)
  have y := first_vertex a e h g (near_limit g t v.pos v.stress v.large)
  rw [o] at y
  let x n := vertices (g n) (r n) (m n)
  have f : Tendsto (fun n => x n 0) atTop (𝓝 (start σ target 1)) := by
    simp_rw [x,zero_vertex];exact y
  have b := control_limit v a j c
  have w : Tendsto (fun n => 2*m n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change m n≤2*m n;omega) (indices v j)
  have z (n : ℕ) : Function.Periodic (x n) d := repeated (g n) ((v.counted n).runs (g n)) _
  obtain ⟨R,u⟩ := high_safe v.pos
  have s : ∀ᶠ n in atTop, Steps (controls (p n) (m n)) (2*m n) (x n) := by
    filter_upwards [v.large.eventually (eventually_ge_atTop R)] with n k
    exact chain _ (u _ k (v.stress n) (g n)) (t n).1 _
  filter_upwards [no_cycle h.1 target_bounds.1 target_bounds.2.ne j f b w z s,
    (indices v j).eventually (eventually_gt_atTop 0)] with n q i
  exact sublap (g n) i q

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.divisor_limit
