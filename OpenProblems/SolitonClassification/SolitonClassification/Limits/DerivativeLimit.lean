import SolitonClassification.Limits.SlowMotion

/-! # Differentiating limits after cancellation of a small primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def focus (x : ℝ) := (atTop : Filter ℕ) ×ˢ 𝓝 x

theorem derivative_limit {x : ℝ} {f : ℕ → ℝ → ℂ} {F : ℝ → ℂ} {v : ℂ}
    {u : ℕ × ℝ → ℂ}
    (e : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (d : ∀ᶠ p in focus x, HasDerivAt (f p.1) (u p) p.2)
    (l : Tendsto u (focus x) (𝓝 v)) : HasDerivAt F v x := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε p
  obtain ⟨P,hP,Q,hQ,H⟩ := eventually_prod_iff.mp
    (d.and ((Metric.tendsto_nhds.mp l ε p)))
  obtain ⟨r,hr,qr⟩ := Metric.eventually_nhds_iff_ball.mp hQ
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  let g (n : ℕ) (t : ℝ) := f n t-(t-x) • v
  have lm : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 (F t-(t-x) • v)) :=
    fun t => (e t).sub_const _
  have b : ∀ᶠ n in atTop, ‖g n y-g n x‖ ≤ ε*‖y-x‖ := by
    filter_upwards [hP] with n hn
    refine (convex_ball x r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f':=fun t => u (n,t)-v) ?_ ?_ (Metric.mem_ball_self hr) hy
    · intro t ht
      have m := (H hn (qr t ht)).1
      have k := ((hasDerivAt_id' t).sub_const x).smul_const v
      rw [one_smul] at k
      exact (m.sub k).hasDerivWithinAt
    · intro t ht
      exact le_of_lt (by rw [←dist_eq_norm];exact (H hn (qr t ht)).2)
  have h := le_of_tendsto ((lm y).sub (lm x)).norm b
  simpa only [sub_self,zero_smul,sub_zero,sub_right_comm (F y)] using h

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.derivative_limit
