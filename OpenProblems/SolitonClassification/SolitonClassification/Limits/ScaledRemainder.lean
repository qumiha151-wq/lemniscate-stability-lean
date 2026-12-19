import SolitonClassification.Limits.NormalizedPair

/-! # Uniform decay after multiplying the two differences by the small parameter -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem bounded_vanish {ι : Type} {l : Filter ι} {u : ι → State} {e : ι → ℝ} {C : ℝ}
    (i : Tendsto e l (𝓝 0)) (h : ∀ᶠ n in l, ‖u n‖≤C) :
    Tendsto (fun n => e n • u n) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (by simpa only [norm_zero,zero_mul] using i.norm.mul_const C :
      Tendsto (fun n => ‖e n‖*C) l (𝓝 0))
  filter_upwards [h] with n b
  rw [norm_smul];gcongr

namespace Pair
variable {r c : ℕ → ℝ} {f g : ℕ → ℝ → State} {z : State}
    (a : Pair r c f g z)
include a

theorem vanish {L : Input → State} (s : ∀ t, ContDiffAt ℝ 1 L (data 0 t,z))
    {ι : Type} {l : Filter ι} {n : ι → ℕ} (i : Tendsto n l atTop)
    (x : ι → ℝ) {e : ι → ℝ} (h : Tendsto e l (𝓝 0)) :
    Tendsto (fun j => e j • amplified L r c f g (n j) (x j)) l (𝓝 0) := by
  obtain ⟨C,_,m⟩ := a.bounded s
  exact bounded_vanish h ((i.eventually m).mono fun _ j => j _)

end Pair

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Pair.vanish
