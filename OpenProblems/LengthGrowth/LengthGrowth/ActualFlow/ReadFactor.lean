import LengthGrowth.ActualFlow.ReadMultiplier

/-! The principal perturbation has Lipschitz constant O(1/R) on the
entire input ball. No pointwise fourth derivative estimate is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)
variable {g j : Forcing} {t : ℝ}

theorem factor_bound (hg : readBall a R D η K M N J ρ g) (t : ℝ) :
    |S.factor g t| ≤ 32/R := by
  have d := S.domain
  have hl := length_min d.ready.speed.le R t
  have hr := zero_lt_one.trans_le d.long
  exact (stretch_pow_diff (d.long.trans hl) ((S.law hg).small t) 4 le_rfl).trans
    ((mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num : (0:ℝ) ≤ 1/2) ((S.law hg).small t)
      hr hl) (by norm_num : (0:ℝ) ≤ 64)).trans_eq (by ring))

theorem factor_difference (hg : readBall a R D η K M N J ρ g)
    (hj : readBall a R D η K M N J ρ j) (t : ℝ) :
    |S.factor j t - S.factor g t| ≤
      128 * (sensitivity D a.w η K M N J * (Real.sqrt R * ‖g-j‖) / R) := by
  have d := S.domain
  have hl := length_min d.ready.speed.le R t
  have hr := zero_lt_one.trans_le d.long
  have he := (S.lip hg hj).2 t
  rw [abs_sub_comm,factor,factor,sub_sub_sub_cancel_right]
  exact (stretch_pow_lip (d.long.trans hl) ((S.law hg).small t)
    ((S.law hj).small t) 4 le_rfl).trans
      (mul_le_mul_of_nonneg_left (div_le_div₀ ((abs_nonneg _).trans he) he hr hl) (by norm_num))

theorem principal_budget (hg : readBall a R D η K M N J ρ g) :
    sourceBudget R a.w η (S.principal g) ((64/R) * S.amount g) := by
  rw [show 64/R * S.amount g = (32/R)*(2*S.amount g) by ring]
  exact (S.top_budget hg).scale _ (S.factor_bound hg)

include S in
theorem sensitivity_pos : 0 < sensitivity D a.w η K M N J := by
  have hc := (S.domain.bounds S.init.modes).cost_pos S.domain.cost (3+J)
  have hp := S.domain.weight
  have hw := S.domain.ready.speed
  have hd := S.domain.ready.control.pos
  unfold sensitivity endCost
  positivity

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.principal_budget
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.factor_difference
