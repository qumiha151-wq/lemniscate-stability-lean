import LengthGrowth.ActualFlow.ReadSeed
import LengthGrowth.ActualFlow.GapRows

/-! Uniform smallness on the load ball of radius C(R) = 1/R.
The moving endpoint estimate holds at every real time, including the
constant extension before zero. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join.ReadFamily

set_option maxHeartbeats 750000

private theorem small_envelopes {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (A C P : ℝ) :
    ∀ᶠ R : ℝ in atTop,
      Real.sqrt R * (1/R) ≤ δ ∧
      C * Real.exp (-(1/128)*R) ≤ ε * (1/R) ∧
      C * (Real.sqrt R * (1/R) + Real.exp (-(1/128)*R)) ≤ ε ∧
      3/2 * (A * Real.exp (-(1/128)*R)) +
        P * (Real.sqrt R * (1/R) + Real.exp (-(1/128)*R)) + Real.exp (-(1/128)*R) ≤ ε := by
  have hr : Tendsto (fun R : ℝ => Real.sqrt R * (1/R)) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop)).sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have hs := Real.sqrt_pos.mpr hR
    rw [id_eq, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp
    exact (Real.sq_sqrt hR.le).symm
  have hl : Tendsto (fun R : ℝ => R / 128) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have he : Tendsto (fun R : ℝ => Real.exp (-(1/128)*R)) atTop (𝓝 0) := by
    refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hl).congr ?_
    intro R
    simp only [Function.comp_apply, pow_zero, one_mul]
    congr 1
    ring
  have hz : Tendsto (fun R : ℝ => C * Real.exp (-(1/128)*R) * R) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hl).const_mul (128*C)
    rw [mul_zero] at h
    refine h.congr ?_
    intro R
    simp only [Function.comp_apply, pow_one, show -(1/128)*R = -(R/128) by ring]
    ring
  have hc := (hr.add he).const_mul C
  have hp := (((he.const_mul A).const_mul (3/2)).add ((hr.add he).const_mul P)).add he
  simp only [add_zero, mul_zero] at hc hp
  filter_upwards [eventually_gt_atTop (0:ℝ),hr.eventually (gt_mem_nhds hδ),
    hz.eventually (gt_mem_nhds hε),hc.eventually (gt_mem_nhds hε),
    hp.eventually (gt_mem_nhds hε)] with R hR h₁ h₂ h₃ h₄
  refine ⟨le_of_lt h₁, ?_, le_of_lt h₃, le_of_lt h₄⟩
  rw [← mul_div_assoc, mul_one]
  exact (le_div_iff₀ hR).mpr (le_of_lt h₂)

theorem small_ball {a : Profile} {D : ℝ} (ha : Matching.Front a) (hw : 0 < a.w)
    (hD : 0 < D) (η K M N J ρ F T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      Real.sqrt R * (1/R) ≤ readRadius D a.w η K M N J ρ / 2 ∧
      S.amount 0 ≤ ε * (1/R) ∧
      ∀ g : Forcing, ‖g‖ ≤ 1/R → Real.sqrt R * S.amount g ≤ ε ∧
        ∀ t, nearScale (lengthAt R a.w t) (S.offset g t) ≤ ε := by
  by_cases hr : 0 < readRadius D a.w η K M N J ρ
  case neg => exact Eventually.of_forall fun _ S => (hr S.domain.pos).elim
  obtain ⟨A,_,ht⟩ := end_tail_integral ha hw hD
  filter_upwards [seed_position ha, small_envelopes (div_pos hr two_pos) hε A (readCost K M N (3+J))
    (sensitivity D a.w η K M N J)] with R hpos h S
  obtain ⟨hrad,hzero,hamt,hnear⟩ := h
  have d := S.domain
  have hr₁ : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt d.long
  have hr₀ : 0 < Real.sqrt R := zero_lt_one.trans_le hr₁
  have hc := (d.bounds S.init.modes).cost_pos d.cost (3+J)
  have hη := d.weight
  have hs : 0 ≤ sensitivity D a.w η K M N J := by unfold sensitivity endCost; positivity
  refine ⟨hrad,?_,?_⟩
  · rw [amount, readAmount, norm_zero, zero_add]
    exact (mul_le_mul (d.cost_le S.init.center)
      ((div_le_self (abs_nonneg _) hr₁).trans hpos) (by positivity) hc.le).trans hzero
  intro g hg
  have hsize := mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg R)
  have hball : readBall a R D η K M N J ρ g := hsize.trans hrad
  constructor
  · rw [amount,readAmount,mul_left_comm,mul_add,mul_div_cancel₀ _ hr₀.ne']
    exact (mul_le_mul (d.cost_le S.init.center) (add_le_add hsize hpos)
      (by positivity) hc.le).trans hamt
  intro t
  have hL : R ≤ lengthAt R a.w t :=
    le_add_of_nonneg_right (mul_nonneg hw.le (le_max_right _ _))
  have he := (S.offset_estimate hball t).trans ((S.length_estimate hball).trans
    (add_le_add (mul_le_mul_of_nonneg_left (ht R d.long).2 (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add hsize hpos) hs)))
  exact (add_le_add he (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hL (by norm_num : -(1/128:ℝ) ≤ 0)))).trans hnear

end LengthGrowth.RotatingFront.Rows.Join.ReadFamily

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.small_ball
