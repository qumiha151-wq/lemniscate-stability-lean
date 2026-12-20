import SolitonClassification.Ray.ProjectedStress

/-! # Bounds on the physical fields in a radial annulus -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure Band (x : Shot) (N a b ε : ℝ) : Prop where
  size : 0 < N
  radius : ∀ t ∈ Icc a b, N/2 ≤ ‖x.X t‖ ∧ ‖x.X t‖ ≤ 2*N
  stress : ∀ t ∈ Icc a b, ‖x.S t‖ ≤ ε*N^2

theorem Shot.stress_lip {x : Shot} {a b N : ℝ} (h : a ≤ b)
    (r : ∀ t ∈ Icc a b, ‖x.X t‖ ≤ 2*N) :
    ‖x.S b‖ ≤ ‖x.S a‖ + 2*N*(b-a) := by
  have i := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun s => (x.F s:ℂ)*Complex.I*x.T s) (C := 2*N)
    (fun s _ => (x.dS s).hasDerivWithinAt) (fun s z => by
      simpa using (x.components s).1.trans (r s (Ico_subset_Icc_self z)))
    b (right_mem_Icc.mpr h)
  have j := norm_add_le (x.S b - x.S a) (x.S a)
  rw [sub_add_cancel] at j
  linarith only [i,j]

namespace Band
variable {x : Shot} {N a b ε : ℝ} (z : Band x N a b ε)
include z

theorem sub {s t : ℝ} (i : a ≤ s) (j : t ≤ b) : Band x N s t ε :=
  ⟨z.size,fun r h => z.radius r ⟨i.trans h.1,h.2.trans j⟩,
    fun r h => z.stress r ⟨i.trans h.1,h.2.trans j⟩⟩

theorem loss (h : a ≤ b) : x.drop a - ε*N^2*(b-a) ≤ x.drop b := by
  have y := rises (f := fun t => x.drop t + ε*N^2*t) h (by
    intro t p
    exact ⟨_,(x.ddrop t).add ((hasDerivAt_id' t).const_mul (ε*N^2)),
      by linarith only [(x.components t).2.2.1,z.stress t p,sq_nonneg (x.F t)]⟩)
  linarith only [y]

end Band

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.stress_lip
#print axioms ClosedSimilarity.Limits.Ray.Band.loss
