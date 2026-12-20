import SolitonClassification.Ray.FadePowers

/-! # Physical curvature and endpoint work on the first half in the radial coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem cube_cover {a b s : ℝ} (o : a ≤ b) (p : s ∈ Icc (a^3) (b^3)) :
    ∃ r ∈ Icc a b, r^3 = s :=
  intermediate_value_Icc o (f := fun r : ℝ => r^3) (by fun_prop) p

namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem physical_front (small : 10*q*L^4 ≤ 1) {r : ℝ} (l : L ≤ r) (b : 2*r ≤ R) :
    |x.k (r^3)| ≤ 1/r ∧ |x.v (r^3)| ≤ 1 := by
  have p : 0 < r := by linarith [h.start]
  have v : 1 ≤ r^2 := one_le_pow₀ (by linarith [h.start])
  have a := (h.front l b (x.jet r).parts.1).trans small
  have e := (h.front l b (x.jet r).parts.2.1).trans small
  simp only [Shot.jet, abs_div, abs_of_pos p, abs_pow] at a e
  field_simp at a e
  constructor
  · rw [le_div_iff₀ p]
    linarith only [a,mul_le_mul_of_nonneg_right v (mul_nonneg (abs_nonneg (x.k (r^3))) p.le)]
  · linarith only [e,mul_le_mul_of_nonneg_right v (abs_nonneg (x.v (r^3)))]

theorem quiet (small : 10*q*L^4 ≤ 1) {M : ℝ} (l : L ≤ M) (b : 2*M ≤ R) :
    (∀ s ∈ Icc (L^3) (M^3), |x.k s| ≤ 1/2) ∧ x.k (M^3)*x.v (M^3) ≤ 1/M := by
  constructor
  · intro s hs
    obtain ⟨r,p,rfl⟩ := cube_cover l hs
    exact (h.physical_front small p.1 (by linarith [p.2])).1.trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith [h.start,p.1]))
  · obtain ⟨a,e⟩ := h.physical_front small l b
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul a e (abs_nonneg _) (by linarith [abs_nonneg (x.k (M^3))])).trans
      (by rw [mul_one])

end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Strip.quiet
