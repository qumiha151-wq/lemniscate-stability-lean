import SolitonClassification.Ray.NormalizedPhase

/-! # Uniform phase asymptotics and positivity away from the turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Run

theorem phase_limit (L q c : ℝ) {b ε : ℝ} (p : 0 < b) (k : b < endTime) (e : 0 < ε) :
    ∃ H : ℝ, ∀ x : Run L q c, H ≤ x.R → ∀ t ∈ Icc 0 b,
      |x.phaseScale t - mass t| < ε := by
  obtain ⟨H,s⟩ := clock_limit L q c k (by positivity : 0 < ε/(2*b))
  obtain ⟨B,h⟩ := clear_long L q (c := c) k
  have z := (tendsto_pow_atTop (α := ℝ) (by decide : 6 ≠ 0)).const_div_atTop
    (crest-BernoulliGeometry.arc (-(π/2)))
  obtain ⟨N,m⟩ := eventually_atTop.1 (z.eventually (gt_mem_nhds (by positivity : 0 < ε/2)))
  refine ⟨max (max H B) N,?_⟩
  intro x a t i
  obtain ⟨⟨r,j⟩,d⟩ := (show (H ≤ x.R ∧ B ≤ x.R) ∧ N ≤ x.R by simpa only [max_le_iff] using a)
  apply lt_of_le_of_lt (x.integral_error (h x j) i (by positivity) (s x r))
  have v := x.seed_error.trans_lt (m x.R d)
  rw [show ε/(2*b)*b = ε/2 by field_simp]
  linarith only [v]

theorem increasing (L q c : ℝ) {a b : ℝ} (p : 0 < a) (u : a ≤ b) (k : b < endTime) :
    ∃ H : ℝ, ∀ x : Run L q c, H ≤ x.R → StrictMonoOn x.phase (Icc a b) := by
  obtain ⟨t,i,g⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr u) density_cont.continuousOn
  obtain ⟨H,s⟩ := clock_limit L q c k (density_pos
    (show t ∈ Ioo 0 endTime from ⟨p.trans_le i.1,i.2.trans_lt k⟩))
  obtain ⟨B,h⟩ := clear_long L q (c := c) k
  refine ⟨max H B,?_⟩
  intro x d
  obtain ⟨y,j⟩ := max_le_iff.mp d
  have f (r) (l : r ∈ Icc a b) := x.phase_d (h x j) (show r ∈ Icc 0 b from ⟨p.le.trans l.1,l.2⟩)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun r l => (f r l).continuousAt.continuousWithinAt)
  intro r m
  have l := interior_subset m
  rw [(f r l).deriv]
  have e := (abs_lt.mp (s _ y r ⟨p.le.trans l.1,l.2⟩)).1
  apply pos_of_mul_pos_left _ (inv_pos.mpr (pow_pos x.pos 6)).le
  rw [← div_eq_mul_inv]
  linarith only [e,show density t ≤ density r from g l]

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.phase_limit
#print axioms ClosedSimilarity.Limits.Ray.Run.increasing
