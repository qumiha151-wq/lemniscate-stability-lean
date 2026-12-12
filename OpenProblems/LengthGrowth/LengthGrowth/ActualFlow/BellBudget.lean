import LengthGrowth.ActualFlow.BellBudgetPoint
import LengthGrowth.ActualFlow.BellTwin

/-! The linear and velocity tails, with a common quadratic time envelope
and parameter difference measured relative to the radius 1/R. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 850000

theorem bell_decay {R ω η t : ℝ} (hR : 1 ≤ R) (hω : 0 < ω)
    (hη : η ≤ ω/256) (ht : 0 ≤ t) :
    Real.exp (-(1/64)*lengthAt R ω t) ≤
      (128:ℝ)^2/R^2 * Real.exp (-(2*η)*t) := by
  have hr := zero_lt_one.trans_le hR
  have he : Real.exp (-(R/128)) ≤ 128/R := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) hr]
    linarith [Real.add_one_le_exp (R/128)]
  rw [lengthAt,max_eq_left ht]
  rw [show -(1/64)*(R+ω*t) = (-(R/128) + -(R/128)) + -(ω/64)*t by ring,
    Real.exp_add,Real.exp_add,← sq,← div_pow]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he 2)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht))
    (Real.exp_pos _).le (sq_nonneg _)

private theorem bell_budget_norm {R ω η t C H : ℝ} {f g : ℝ → ℝ}
    (hR : 1 ≤ R) (hw : 0 < ω) (hη : η ≤ ω/256) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ x ∈ Icc 0 (lengthAt R ω t),
      BellPair H (C * Real.exp (-(1/64)*lengthAt R ω t)) (f x) (g x)) :
    let L := lengthAt R ω t
    PairSq L H (C*128^2/R^2 * (1+Real.sqrt L) * Real.exp (-(2*η)*t)) f g := by
  let L := lengthAt R ω t
  have hL : 0 ≤ L := (zero_le_one.trans hR).trans (length_min hw.le R t)
  have hp : PairSup L H (C * Real.exp (-(1/64)*L)) f g :=
    ⟨⟨by positivity,hf,fun x hx => (hb x hx).left⟩,
      ⟨by positivity,hg,fun x hx => (hb x hx).right⟩,
      ⟨by positivity,hf.sub hg,fun x hx => (hb x hx).diff⟩⟩
  refine (hp.norm hL).up₂ hH ?_
  have he := bell_decay hR hw hη ht
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he hC)
    (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg L) (by positivity)).trans_eq ?_
  unfold L
  ring

namespace ReadFamily

variable {a : Profile} {D η : ℝ}

theorem tail_budget (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D)
    (hη : 0 < η) (hη' : η ≤ a.w / 256) (K M N J ρ F T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      ∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R → ∀ᵐ t ∂half,
        let L := lengthAt R a.w t
        let H := R*‖g-j‖
        let P := A/R^2 * (1+Real.sqrt L) * Real.exp (-(2*η)*t)
        PairSq L H P (S.tailPart g t) (S.tailPart j t) := by
  obtain ⟨C,hC,h⟩ := tail_point ha hw hD hη K M N J ρ F T
  refine ⟨C*128^2,by positivity,?_⟩
  filter_upwards [h] with R hR S g j hg hj
  filter_upwards [hR S g j hg hj,half_pos] with t hb ht
  exact bell_budget_norm S.domain.long hw hη' ht.le hC.le
    (mul_nonneg (zero_le_one.trans S.domain.long) (norm_nonneg _))
    (S.tailPart_cont g t) (S.tailPart_cont j t) hb

end ReadFamily
#print axioms bell_decay
#print axioms ReadFamily.tail_budget
end LengthGrowth.RotatingFront.Rows.Join
