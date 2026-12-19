import SolitonClassification.Limits.CollapsingPeriod

/-! # Shrinking cycle forces any normalized limit into the kernel -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

namespace Pair
variable {r c : ℕ → ℝ} {f g : ℕ → ℝ → State} {z : State}
    (a : Pair r c f g z)
include a

theorem kernel (u : ∀ n, Function.Periodic (f n) (tick (r n)))
    (v : ∀ n, Function.Periodic (g n) (tick (r n)))
    (m : ∀ n, ∃ x, ‖gap c f g n x‖=1) :
    ∃ d : State, ‖d‖=1 ∧ fderiv ℝ mean z d=0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x : ℕ → ℝ,
        Tendsto (fun n => gap c f g (φ n) (x n)) atTop (𝓝 d) := by
  obtain ⟨φ,i,D,t,l⟩ := a.limit_equation
  have p (n : ℕ) : Function.Periodic (gap c f g n) (tick (r n)) :=
    ((u n).sub (v n)).smul (c n)
  have k := shifted_limit (f:=gap c f g ∘ φ) (a.limit.comp i.tendsto_atTop)
    (fun n => (a.first _).positive) (fun n => p _) (t 0)
  refine ⟨D 0,?_,?_,φ,i,k⟩
  · choose x j using m
    exact tendsto_nhds_unique (k (x ∘ φ)).norm
      (tendsto_const_nhds.congr fun n => (j (φ n)).symm)
  have e : D=fun _ => D 0 := by
    funext s
    exact tendsto_nhds_unique ((t s).comp (tendsto_id.prodMk tendsto_const_nhds))
      (k (fun _ => s))
  have h := l 0
  conv at h => enter [1];rw [e]
  exact h.unique (hasDerivAt_const _ _)

end Pair

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Pair.kernel
