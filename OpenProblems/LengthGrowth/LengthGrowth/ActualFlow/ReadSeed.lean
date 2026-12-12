import LengthGrowth.ActualFlow.ReadMain

/-! Size of the solved length correction. The estimate holds on the
whole positive time axis and includes the response to the actual load. -/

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

theorem offset_estimate (hg : readBall a R D η K M N J ρ g) (t : ℝ) :
    |S.offset g t| ≤ ∫ r, |S.speed g r| ∂half := by
  have hb := S.law hg
  have hi := (hb.velocity S.domain.ready (S.data hg)).1
  have h₀ : ∀ t : ℝ, (0:ℝ) = ∫ _ in (0:ℝ)..(max t 0), (0:ℝ) := by simp
  have hm := end_primitive_dist hi (integrable_zero _ _ _) hb.integral
    (c := fun _ => 0) h₀ t
  simp only [Pi.zero_apply,sub_zero] at hm
  exact hm

theorem length_estimate (hg : readBall a R D η K M N J ρ g) :
    (∫ t, |S.speed g t| ∂half) ≤
      3/2 * (∫ t, endTail a D (lengthAt R a.w t) ∂half) +
      sensitivity D a.w η K M N J * (Real.sqrt R * ‖g‖ + |position R (truncated a R)|) := by
  have d := S.domain
  have hr := Real.sqrt_pos.mpr (zero_lt_one.trans_le d.long)
  have hd := d.ready.control.pos
  have hw := d.ready.speed
  have hp := d.weight
  have he : 0 < endCost a.w η := by unfold endCost; positivity
  refine ((S.path hg).size d.ready d.weight (S.nonneg _) (S.enters hg)).trans
    (add_le_add le_rfl ?_)
  rw [amount,readAmount,sensitivity,
    show Real.sqrt R * ‖g‖ + |position R (truncated a R)| =
      Real.sqrt R * (‖g‖ + |position R (truncated a R)| / Real.sqrt R) by
      rw [mul_add,mul_div_cancel₀ _ hr.ne']]
  have hc := d.cost_le S.init.center
  calc
    _ ≤ 2*D * (endCost a.w η * Real.sqrt R * (readCost K M N (3+J) *
        (‖g‖ + |position R (truncated a R)| / Real.sqrt R))) := by gcongr
    _ = _ := by ring

theorem seed_size (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D) (hF : 0 < F)
    (η K M N J ρ T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      let g := S.init.g
      let B := (A + sensitivity D a.w η K M N J * (Real.sqrt R * Real.sqrt F + 1)) *
        Real.exp (-(1/128)*R)
      (∫ t, |S.speed g t| ∂half) ≤ B ∧ ∀ t, |S.offset g t| ≤ B := by
  obtain ⟨A,hA,ht⟩ := end_tail_integral ha hw hD
  refine ⟨3/2*A,by positivity,?_⟩
  filter_upwards [seed_position ha] with R hr S
  have d := S.domain
  have hi := S.inside
  have hη := d.weight
  have hc := (d.bounds S.init.modes).cost_pos d.cost (3+J)
  have hs : 0 ≤ sensitivity D a.w η K M N J := by unfold sensitivity endCost; positivity
  have hd : ‖S.init.g‖ ≤ Real.sqrt F * Real.exp (-(1/128)*R) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hF.le, ← Real.exp_nat_mul,
      show (2:ℕ) * (-(1/128)*R) = -(1/64)*R by push_cast; ring]
    exact S.init.size
  have he := (S.length_estimate hi).trans (add_le_add
    (mul_le_mul_of_nonneg_left (ht R d.long).2 (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg R)) hr) hs))
  dsimp only
  refine ⟨he.trans_eq (by ring),fun t => (S.offset_estimate hi t).trans (he.trans_eq (by ring))⟩

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.length_estimate
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.seed_size
