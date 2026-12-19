import SolitonClassification.Limits.Averaging

/-! # Passage to the limit without convergence of the fast tangent -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Clock.average {x : ℝ} (c : Clock x)
    {G Z : ℝ → ℂ} {m a b : ℂ} {A B : ℕ × ℝ → ℂ}
    {f : ℕ → ℝ → ℂ} {F : ℝ → ℂ}
    (bd : ∃ r, ∀ s, ‖G s‖≤r) (unit : ∀ s, ‖Z s‖=1)
    (d : ∀ s, HasDerivAt G (Z s-m) s)
    (u : Tendsto A (focus x) (𝓝 a)) (v : Tendsto B (focus x) (𝓝 b))
    (e : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (k : ∀ᶠ p in focus x, HasDerivAt (f p.1) (A p*Z (c.g p.1 p.2)+B p) p.2) :
    HasDerivAt F (a*m+b) x := by
  let U := fun p : ℕ × ℝ => a/c.b*(↑(c.speed p/c.scale p.1):ℂ)
  have w : Tendsto U (focus x) (𝓝 a) := by
    have r := c.rate.ofReal.const_mul (a/c.b)
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr c.bp.ne')] at r
    exact r
  let r := fun p : ℕ × ℝ => Z (c.g p.1 p.2)
  have h : Tendsto (fun p => (A p-U p)*r p) (focus x) (𝓝 0) := by
    have j := u.sub w
    rw [sub_self] at j
    exact j.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a:=1)
      (Eventually.of_forall fun p => (unit (c.g p.1 p.2)).le))
  have l := h.add ((w.mul_const m).add v)
  rw [zero_add] at l
  refine derivative_limit (f:=fun n => f n-c.sub a G n) (fun t => ?_) ?_ l
  · simpa only [Pi.sub_apply,sub_zero] using (e t).sub (c.vanishes bd a t)
  · filter_upwards [k,c.derivative d a] with p i j
    apply (i.sub j).congr_deriv
    dsimp only [U,r]
    ring

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Clock.average
