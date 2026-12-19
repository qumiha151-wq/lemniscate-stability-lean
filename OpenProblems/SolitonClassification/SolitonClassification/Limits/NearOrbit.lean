import SolitonClassification.Limits.CompactData

/-! # Uniform approach to a single averaged state -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

def Near (f : ℕ → ℝ → State) (z : State) : Prop :=
  ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, ∀ x, dist (f n x) z<δ

namespace Near
variable {f : ℕ → ℝ → State} {z : State} (h : Near f z)
include h

theorem sample {ι : Type} {l : Filter ι} {n : ι → ℕ} (i : Tendsto n l atTop) (x : ι → ℝ) :
    Tendsto (fun j => f (n j) (x j)) l (𝓝 z) :=
  Metric.tendsto_nhds.mpr fun _ p => (i.eventually (h _ p)).mono fun _ k => k _

theorem comp {φ : ℕ → ℕ} (i : StrictMono φ) : Near (f ∘ φ) z :=
  fun δ d => i.tendsto_atTop.eventually (h δ d)

theorem shift (u : ℕ → ℝ) : Near (fun n t => f n (t+u n)) z :=
  fun δ d => (h δ d).mono fun _ k _ => k _

end Near

theorem eps_limit {r : ℕ → ℝ} (h : Tendsto r atTop atTop) :
    Tendsto (fun n => eps (r n)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (h.const_mul_atTop (by norm_num : (0:ℝ)<2))

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Near.sample
#print axioms ClosedSimilarity.Limits.Phased.eps_limit
