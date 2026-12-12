import LengthGrowth.ActualFlow.ScaleJoint
import LengthGrowth.ActualFlow.ScaleDecay

/-! The actual weighted residual defines a forcing term on the two half-lines.
Its squared L² norm decays exponentially in the initial length, uniformly
in the time weight below the stated threshold. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

private theorem square_slice {f : ℝ → ℝ} {L M : ℝ} (hL : 1 ≤ L)
    (hf : ∀ x ∈ Icc (0:ℝ) L, |f x| ≤ M * (1+L) * Real.exp (-(1/64)*L)) (b : ℝ) :
    (∫ x in (0:ℝ)..L, (Real.exp b * f x)^2) ≤
      M^2 * ((1+L) * (Real.exp b * ((1+L) * Real.exp (-(1/64)*L)))^2) := by
  have hp := zero_le_one.trans hL
  let A := (Real.exp b * (M * (1+L) * Real.exp (-(1/64)*L)))^2
  have he : ‖∫ x in (0:ℝ)..L, (Real.exp b * f x)^2‖ ≤ A * |L-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Icc 0 L := (uIcc_of_le hp) ▸ uIoc_subset_uIcc hx
    rw [Real.norm_eq_abs,abs_pow,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hf x hx') (Real.exp_pos _).le) 2
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hp] at he
  refine ((le_abs_self _).trans he).trans ?_
  have hn : 0 ≤ A := sq_nonneg _
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hn).trans_eq
    (by unfold A; ring)

private theorem length_lower {R w : ℝ} (hR : 1 ≤ R) (hw : 0 < w) :
    ∀ t, 1 ≤ lengthAt R w t := fun t =>
  hR.trans (le_add_of_nonneg_right (mul_nonneg hw.le (le_max_right t 0)))

theorem base_cost {a : Profile} (ha : Matching.Front a) (hw : 0 < a.w) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ η : ℝ, η ≤ a.w/256 →
      Corrector.Cost (baseForce a (lengthAt R a.w)) R a.w η
        (C * Real.exp (-(1/64)*R)) := by
  obtain ⟨M,hM,hm⟩ := truncated_residual ha
  obtain ⟨D,hD,hd⟩ := decay_square_uniform hw
  refine ⟨M^2*D,by positivity,fun R hR η hη => ?_⟩
  obtain ⟨g,hg,_,hb,hi⟩ := hd R hR
  have hc := base_cont a (length_cont R a.w) (length_lower hR hw)
  apply moving_cost hR hw.le hc (hg.const_mul (M^2))
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
  intro t ht
  have hL : 1 ≤ R+a.w*t := hR.trans (le_add_of_nonneg_right (mul_nonneg hw.le ht))
  refine (square_slice hL ?_ (η*t)).trans
    (mul_le_mul_of_nonneg_left (hb η hη t ht) (sq_nonneg _))
  intro x hx
  rw [baseForce,lengthAt,max_eq_left ht]
  exact hm _ hL _ hx

theorem base_load {a : Profile} (ha : Matching.Front a) (hw : 0 < a.w) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ η : ℝ, η ≤ a.w/256 → ∃ g : Forcing,
      ‖g‖^2 ≤ C * Real.exp (-(1/64)*R) ∧
      Reads g (fun t x => ((Real.exp (η*t) * baseForce a (lengthAt R a.w) t x : ℝ) : ℂ)) := by
  obtain ⟨C,hC,hc⟩ := base_cost ha hw
  refine ⟨C,hC,fun R hR η hη => ?_⟩
  have hp := length_lower hR hw
  refine cost_lift hR hw.le (base_cont a (length_cont R a.w) hp) ?_ (hc R hR η hη)
  intro t ht x hx
  exact base_supported a hp t x (by rwa [lengthAt,max_eq_left ht])

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.base_cost
#print axioms LengthGrowth.RotatingFront.Rows.Join.base_load
