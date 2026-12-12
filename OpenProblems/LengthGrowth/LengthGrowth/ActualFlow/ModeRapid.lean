import LengthGrowth.ActualFlow.ModeAbsolute

/-! For times separated from the starting slice by a positive gap,
the homogeneous term is smaller than any power. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

theorem mode_rapid {α δ M : ℝ} (ha : 0 < α) (hd : 0 < δ) (hM : 0 ≤ M) (r : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ d : ℝ, δ ≤ d →
      Real.exp (-(α*N^4)*d) * M ≤ 1/(N^(r+2))^2 := by
  let β := α*δ
  have hb : 0 < β := mul_pos ha hd
  have ht : Tendsto (fun N : ℝ => β*N) atTop atTop := tendsto_id.const_mul_atTop hb
  have hl : Tendsto (fun N : ℝ => N^((r+2)*2) * Real.exp (-(β*N)) * M) atTop (𝓝 0) := by
    have he := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero ((r+2)*2)).comp ht).const_mul
      (β⁻¹ ^ ((r+2)*2))).mul_const M
    rw [mul_zero,zero_mul] at he
    refine he.congr fun N => ?_
    simp only [Function.comp_apply]
    rw [← mul_assoc,← mul_pow,inv_mul_cancel_left₀ hb.ne']
  filter_upwards [eventually_ge_atTop (1:ℝ),hl.eventually (gt_mem_nhds zero_lt_one)]
    with N hn hk d hd'
  have hp := zero_lt_one.trans_le hn
  have he : -(α*N^4)*d ≤ -(β*N) := by
    have hg := mul_le_mul (mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide : (4:ℕ) ≠ 0))
      ha.le) hd' hd.le (by positivity)
    unfold β
    linarith only [hg]
  rw [le_div_iff₀ (by positivity : 0 < (N^(r+2))^2),← pow_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hM) (by positivity)).trans
      (by linarith only [hk])

theorem mode_gain {N α C E M d : ℝ} (hn : 1 ≤ N) (ha : 0 < α) (hc : 0 ≤ C)
    (r : ℕ) (hd : Real.exp (-(α*N^4)*d)*M ≤ 1/(N^(r+2))^2)
    (he : E ≤ Real.exp (-(α*N^4)*d)*M + (C*N^4/(N^r)^2)/(α*N^4)^2) :
    E ≤ (Real.sqrt (1+C/α^2))^2/(N^(r+2))^2 := by
  have hp := zero_lt_one.trans_le hn
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1+C/α^2)]
  refine he.trans ((add_le_add hd (le_refl _)).trans_eq ?_)
  rw [pow_add]
  field_simp

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_rapid
#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_gain
