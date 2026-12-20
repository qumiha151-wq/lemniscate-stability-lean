import SolitonClassification.Limits.ObservableBounds

/-! # The accumulated phase error tends to zero even for a varying nearest index -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

variable {δ B : ℝ} {p : ℕ → Profile} {u : ℕ → ℝ} (d : 0<δ)
    (h : Tendsto (fun n => (p n).H) atTop atTop)
    (b : ∀ᶠ n in atTop, ¬(p n).TwoRoots ∧ Returns δ B (p n) (u n))
include d h b

theorem total_phase :
    Tendsto (fun n => (waves (p n) (u n):ℝ)*period/(p n).H-
      turns (p n) (u n)*(2*quarterMass (stressRatio (p n)))) atTop (𝓝 0) := by
  obtain ⟨R,C,_,g⟩ := bounded_turns (B:=B) d
  obtain ⟨i,_,j,_⟩ := asymptotic d h b
  have t := j.abs.const_mul (C*period)
  rw [abs_zero,mul_zero] at t
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
  filter_upwards [h.eventually (eventually_ge_atTop R),b,i] with n r f y
  have z := y.1
  rw [Real.norm_eq_abs,half_mass_formula _ _ (by omega),abs_mul,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) period_pos.le)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (g _ r f.1 _ f.2) period_pos.le) (abs_nonneg _)

theorem waves_infinite : Tendsto (fun n => waves (p n) (u n)) atTop atTop := by
  have j := mass_pos 0
  have t := h.atTop_mul_const (show 0<massRatio 0/2 by positivity)
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  refine tendsto_atTop_mono' atTop ?_ t
  filter_upwards [uniform_estimate d h b (show 0<massRatio 0/2 by positivity)] with n y
  have v : massRatio 0≤massRatio (stressRatio (p n)) := by
    have a := omega0_pos
    have w := period_pos
    unfold massRatio quarterMass
    norm_num
    gcongr
    exact le_mul_of_one_le_right pi_pos.le (le_add_of_nonneg_right (sq_nonneg _))
  have i := (abs_lt.mp y.mass).1
  rw [massError,observedMass] at i
  have r : 1≤(turns (p n) (u n):ℝ) := by exact_mod_cast y.positive
  have x := (p n).Hp
  have k : massRatio 0/2≤(waves (p n) (u n):ℝ)/(turns (p n) (u n)*(p n).H) :=
    by linarith only [v,i]
  have z := (le_div_iff₀ (by positivity)).mp k
  rw [mul_comm]
  apply le_trans _ z
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_mul_of_one_le_left x.le r

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.total_phase
#print axioms ClosedSimilarity.Limits.Selected.waves_infinite
