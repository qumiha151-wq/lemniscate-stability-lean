import SolitonClassification.Limits.AngularFlux

/-! # Exponential rotation errors disappear in the second order angular quotient -/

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

include d b h k a

theorem extra_zero :
    Tendsto (fun n => ∫ y in (0:ℝ)..u n, extra (G n) y) atTop (𝓝 0) := by
  obtain ⟨c,C,i,_,e⟩ := extra_exp d
  have v := ((Real.tendsto_exp_atBot.comp
    (h.const_mul_atTop_of_neg (neg_lt_zero.mpr i))).const_mul C).mul k
  rw [mul_zero,zero_mul] at v
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ v
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with n z
  simpa only [sub_zero,abs_of_pos (a n).positive] using!
    (intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=u n)
      (f:=extra (G n)) (fun t _ => e _ _ (b n) z t))

theorem factor_limit {z : Slow}
    (l : Approach (fun n => arc (G n)) (fun n => speed (P n) true) z) :
    Tendsto (fun n => angularFactor (P n) (u n)*(arc (G n)).argument (P n).H⁻¹ 0)
      atTop (𝓝 (∫ y in (0:ℝ)..T, z.density y)) := by
  have c := l.drift_limit (s:=0) (tendsto_inv_atTop_zero.comp h)
    (ex:=fun n => ex (P n)) (ey:=fun n => ey (P n))
    (fun n => follows (G n)) (fun n => regular (G n))
    (fun n => speed_cont (G n)) tendsto_const_nhds k
  have v := c.add (extra_zero G d b h k a)
  rw [add_zero] at v
  exact v.congr fun n => integral_factor (G n) (a n)


end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.extra_zero
#print axioms ClosedSimilarity.Limits.Selected.Physical.factor_limit
