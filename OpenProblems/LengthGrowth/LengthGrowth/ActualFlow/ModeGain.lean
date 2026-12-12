import LengthGrowth.ActualFlow.ModeImprove
import LengthGrowth.ActualFlow.ModeShell

/-! The sum of absolute values in each dyadic block has a majorant
summable over all blocks and uniform in time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

def modeShellSum (W : ℝ → Fin 5 → ℝ → ℝ) (r n : ℕ) (t : ℝ) :=
  ∑ i ∈ modeShell (2^n), |mode_freq i ^ r * modeValue W (mode_freq i) t|

theorem UnitFlow.mode_gain_sum (h : UnitFlow R ω l W Q)
    {s a : ℝ} (hs : 0 < s) (ha : s < a) (ht : a ≤ T) (r : ℕ)
    (hf : modeBandBound l W s T r) :
    ∃ B : ℕ → ℝ, Summable B ∧
      ∀ n, ∀ t ∈ Icc a T, modeShellSum W (r+1) n t ≤ B n := by
  obtain ⟨D,_,hd⟩ := h.mode_improve hs ha ht r hf
  have hi : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hi.eventually hd)
  obtain ⟨A,_,hA⟩ := h.mode_absolute_bound (hs.trans ha) ht
  let B := fun n : ℕ => if k ≤ n then 2^(r+1)*D/Real.sqrt ((2:ℝ)^n)
    else ∑ i ∈ modeShell (2^n), |mode_freq i ^ (r+1)| * A i
  have hb : Summable B := by
    apply (summable_congr_atTop (f₁ := fun n : ℕ => 2^(r+1)*D/Real.sqrt ((2:ℝ)^n))
      (g₁ := B) ?_).mp (mode_root_summable r D)
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [B,if_pos hn]
  refine ⟨B,hb,?_⟩
  intro n t hx
  unfold B
  split_ifs with hn
  · have hnum : ((modeShell (2^n)).card : ℝ) ≤ (2:ℝ)^n := by
      exact_mod_cast card_modeShell (2^n)
    apply hk n hn (modeShell (2^n)) hnum _ t hx
    intro i hi
    have he := mem_dyadic_modeShell.mp hi
    rw [pow_succ'] at he
    exact ⟨he.1,he.2.le⟩
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hA i t hx).1 (abs_nonneg _)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_gain_sum
