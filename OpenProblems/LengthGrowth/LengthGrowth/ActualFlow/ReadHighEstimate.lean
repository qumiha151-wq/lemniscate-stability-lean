import LengthGrowth.ActualFlow.ReadFactor

/-! The large derivative in the exact residual is perturbative even
on the largest admissible ball. The gain is inverse initial length. -/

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

def topCost (D w η K M N J : ℝ) :=
  128*readCost K M N (3+J) + 512*sensitivity D w η K M N J * endRadius D w η

include S in
theorem topCost_pos : 0 < topCost D a.w η K M N J := by
  have hu := S.sensitivity_pos
  have hc := (S.domain.bounds S.init.modes).cost_pos S.domain.cost (3+J)
  have he := endRadius_pos S.domain.ready.control.pos S.domain.ready.speed S.domain.weight
  unfold topCost
  positivity

theorem principal_difference (hg : readBall a R D η K M N J ρ g)
    (hj : readBall a R D η K M N J ρ j) :
    sourceBudget R a.w η (S.principal g - S.principal j)
      (topCost D a.w η K M N J / R * ‖g-j‖) := by
  have hR := zero_lt_one.trans_le S.domain.long
  have hA := (S.domain.bounds S.init.modes).cost_pos S.domain.cost S.init.C
  have hd := S.sensitivity_pos
  have he := endRadius_pos S.domain.ready.control.pos S.domain.ready.speed S.domain.weight
  have hn := S.nonneg j
  have hP := S.topCost_pos
  let B := topCost D a.w η K M N J / R * ‖g-j‖
  let f (t x : ℝ) := S.factor g t * (S.top g t x - S.top j t x)
  let k (t x : ℝ) := (S.factor j t - S.factor g t) * S.top j t x
  have eq : S.principal g - S.principal j = f - k := by
    funext t x
    simp only [Pi.sub_apply,principal,f,k]
    ring
  have hf : sourceBudget R a.w η f (B/2) := by
    refine ((S.top_difference hg hj).scale _ (S.factor_bound hg)).mono (by positivity) ?_
    have hc : 128 * readCost K M N S.init.C ≤ topCost D a.w η K M N J :=
      (mul_le_mul_of_nonneg_left (S.domain.cost_le S.init.center) (by norm_num)).trans
        (le_add_of_nonneg_right (by positivity))
    unfold B
    exact le_trans (le_of_eq (show 32/R * (2*readCost K M N S.init.C*‖g-j‖) =
       (128 * readCost K M N S.init.C / R * ‖g-j‖)/2 by ring)) (by gcongr)
  have hk : sourceBudget R a.w η k (B/2) := by
    refine ((S.top_budget hj).scale _ (S.factor_difference hg hj)).mono (by positivity) ?_
    have hc : 512*sensitivity D a.w η K M N J * (Real.sqrt R * S.amount j) ≤
        topCost D a.w η K M N J :=
      (mul_le_mul_of_nonneg_left (S.enters hj) (by positivity)).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num)
          ((S.domain.bounds S.init.modes).cost_pos S.domain.cost _).le))
    unfold B
    calc
      _ = (512*sensitivity D a.w η K M N J * (Real.sqrt R * S.amount j) /
          R * ‖g-j‖)/2 := by ring
      _ ≤ _ := by gcongr
  have hm (p : Forcing) (t : ℝ) :
      MemLp (S.top p t) 2 (endMeasure (lengthAt R a.w t)) :=
    S.init.P.fourth_mem S.init.modes p t
  rw [eq]
  exact hf.sub_half hk (Eventually.of_forall fun t => ((hm g t).sub (hm j t)).const_mul _)
    (Eventually.of_forall fun t => (hm j t).const_mul _) (by unfold B; positivity)

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.principal_difference
