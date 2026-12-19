import SolitonClassification.Limits.NormalizePeak

/-! # Comparison with the next oscillation at exactly the same phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

def tick (r : ℝ) := cycle/r
def advance (r : ℝ) (f : ℝ → State) (x : ℝ) := f (x+tick r)
def span (r : ℝ) (k : ℕ) := k*tick r

theorem Trajectory.continuous {r : ℝ} {f : ℝ → State} (a : Trajectory r f) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (a.derivative t).continuousAt

theorem tick_next {r : ℝ} (i : 0<r) (x : ℝ) :
    phase r (x+tick r)=phase r x+cycle := by
  rw [phase,phase,tick,mul_add,mul_div_cancel₀ _ i.ne'];ring

theorem Trajectory.next {r : ℝ} {f : ℝ → State} (a : Trajectory r f) :
    Trajectory r (advance r f) := by
  refine ⟨a.positive,fun x => a.live _,fun x => ?_,fun x => ?_⟩
  · simpa only [advance,tick_next a.positive,M_p _,V_p _] using a.forward (x+tick r)
  apply ((a.derivative _).scomp x ((hasDerivAt_id' x).add_const (tick r))).congr_deriv
  simp only [advance,one_smul,waveField,tick_next a.positive,M_p _,V_p _]

structure Multiple (r : ℝ) (f : ℝ → State) (k : ℕ) : Prop extends Trajectory r f where
  cycles : 1≤k
  repeats : Function.Periodic f (span r k)
  varies : ¬Function.Periodic f (tick r)

namespace Multiple
variable {r : ℝ} {f : ℝ → State} {k : ℕ} (a : Multiple r f k)
include a

theorem long : 0<span r k := by
  have j : 0<(k:ℝ) := by exact_mod_cast (show 0<k from a.cycles)
  exact mul_pos j (div_pos cycle_pos a.positive)

theorem next_period : Function.Periodic (advance r f) (span r k) := by
  intro x
  simp only [advance,add_right_comm x (span r k),a.repeats _]

theorem normalized :
    ∃ c : ℝ, (∀ x, ‖c • (advance r f x-f x)‖≤1) ∧
      ∃ x∈Icc 0 (span r k), ∃ y∈Icc 0 (span r k),
        1≤‖c • (advance r f x-f x)-c • (advance r f y-f y)‖ := by
  have j : advance r f≠f := fun e => a.varies fun x => congrFun e x
  obtain ⟨c,_,m,x,i,h⟩ := normalize_peak a.long a.next.continuous a.continuous
    a.next_period a.repeats j
  exact ⟨c,m,x,i,cyclic_separation (c:=c) (div_pos cycle_pos a.positive)
    a.cycles a.repeats h⟩

end Multiple

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Multiple.normalized
