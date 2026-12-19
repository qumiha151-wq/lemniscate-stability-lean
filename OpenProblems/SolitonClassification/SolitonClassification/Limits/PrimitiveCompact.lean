import SolitonClassification.Limits.LocalPrimitive
import SolitonClassification.Limits.CompactFamily

/-! # Compactness of cumulative bending on unbounded domains -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem primitive_bound (s t : ℝ) : dist (p.slow.primitive s) (p.slow.primitive t)≤dist s t := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub,←one_mul ‖s-t‖]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (p.slow.primitive_d x).hasDerivWithinAt)
    (fun x _ => (p.slow.density_le x).trans (p.slow_unit x)) (mem_univ _) (mem_univ _)

theorem primitives (p : ℕ → Profile) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ,
      ∀ t, Tendsto (fun n => (p (φ n)).slow.primitive t) atTop (𝓝 (f t)) := by
  let g := fun (n : ℕ) (t : ℚ) => (p n).slow.primitive t
  have k := isCompact_pi_infinite (fun q : ℚ => isCompact_closedBall (0:ℝ) ‖(q:ℝ)‖)
  have i (n : ℕ) (t : ℚ) : g n t∈Metric.closedBall (0:ℝ) ‖(t:ℝ)‖ := by
    have e := (p n).primitive_bound t 0
    rw [Motion.primitive_zero,dist_zero_right] at e
    exact Metric.mem_closedBall.mpr (by simpa [g] using e)
  obtain ⟨a,_,φ,hφ,m⟩ := k.tendsto_subseq (x:=g) i
  have u (s : ℝ) := dense_to_real (f:=fun n t => (p (φ n)).slow.primitive t)
    zero_lt_one (fun n r t => by rw [one_mul];exact (p (φ n)).primitive_bound r t)
    (fun t => (tendsto_pi_nhds.mp m t).cauchySeq) s
  choose f b using fun s => cauchySeq_tendsto_of_complete (u s)
  exact ⟨φ,hφ,f,b⟩

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.primitives
