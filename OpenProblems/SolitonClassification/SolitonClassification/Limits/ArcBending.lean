import SolitonClassification.Limits.FullEnergy

/-! # Moving endpoints and passage from an arc to the measured full energy -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Profile
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem primitive_limit (s : ℝ) :
    Tendsto (fun n => (p n).slow.primitive s) atTop (𝓝 (mass W s)) :=
  (mass_compact a (isCompact_singleton (x:=s))).tendsto_at (mem_singleton _)

theorem moving {u : ℕ → ℝ} {s : ℝ} (h : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => (p n).slow.primitive (u n)) atTop (𝓝 (mass W s)) := by
  have b := (tendsto_iff_dist_tendsto_zero.mp h).add
    (tendsto_iff_dist_tendsto_zero.mp (primitive_limit a s))
  rw [zero_add] at b
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_triangle _ ((p n).slow.primitive s) _).trans
      (add_le_add_left ((p n).primitive_bound (u n) s) _)) b

theorem energy_limit {L : ℝ} (h : Tendsto (fun n => (p n).length) atTop (𝓝 L)) :
    Tendsto (fun n => (p n).energy) atTop (𝓝 (mass W L)) := by
  refine (moving a h).congr ?_
  intro n
  simpa only [zero_add,Motion.primitive_zero,sub_zero] using (p n).integral 0

theorem arc_energy {s t b : ℝ} (h : ∀ᶠ n in atTop, t-s≤(p n).length)
    (k : ∀ n, (p n).energy ≤ b) : mass W t-mass W s ≤ b := by
  refine le_of_tendsto ((primitive_limit a t).sub (primitive_limit a s)) ?_
  exact h.mono fun n hn => ((p n).primitive_le hn).trans (k n)
end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.energy_limit
#print axioms ClosedSimilarity.Limits.Profile.arc_energy
