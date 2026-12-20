import SolitonClassification.Limits.ScaledChange

/-! # A vanishing limiting integral for mixed rotating and dilating supports -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

variable {P : ℕ → Exponential.Circuit} (G : ∀ n, (P n).slow.Chart)
  {δ : ℝ} (d : 0<δ) (b : ∀ n, δ≤(P n).minimumStress)
  (h : Tendsto (fun n => (P n).H) atTop atTop)
  {u : ℕ → ℝ} {T : ℝ} (k : Tendsto u atTop (𝓝 T))
  (a : ∀ n, (P n).SupportLap (u n))
  (t : ∀ n, ∃ j : ℤ, turn (P n) (u n)=j*π)

include d b h k a t

theorem tends_zero :
    Tendsto (fun n => ∫ y in (0:ℝ)..u n, main (G n) y) atTop (𝓝 0) := by
  obtain ⟨c,C,i,_,e⟩ := integral_exp d
  have v := ((Real.tendsto_exp_atBot.comp
    (h.const_mul_atTop_of_neg (neg_lt_zero.mpr i))).const_mul C).mul k
  rw [mul_zero,zero_mul] at v
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ v
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with n z
  obtain ⟨j,m⟩ := t n
  exact e _ _ (b n) z _ (a n) _ m

theorem limit_zero {z : Slow}
    (l : Approach (fun n => arc (G n)) (fun n => speed (P n) true) z) :
    (∫ y in (0:ℝ)..T, z.density y)=0 := by
  have c := l.drift_limit (s:=0) (tendsto_inv_atTop_zero.comp h)
    (ex:=fun n => ex (P n)) (ey:=fun n => ey (P n))
    (fun n => follows (G n)) (fun n => regular (G n))
    (fun n => speed_cont (G n)) tendsto_const_nhds k
  exact tendsto_nhds_unique c (tends_zero G d b h k a t)

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.tends_zero
#print axioms ClosedSimilarity.Limits.Selected.Physical.limit_zero
