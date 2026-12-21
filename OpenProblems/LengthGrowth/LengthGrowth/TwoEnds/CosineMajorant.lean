import LengthGrowth.TwoEnds.CosineSynthesis

/-! # Summable frequency envelopes for all positive strips -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

def coefficients (t : ℝ) (i : ℕ) := M.mode (nu i) t

theorem Modal.majorant (h : M.Modal) (hs : 0 < s) (ha : s < a) (ht : a ≤ T) (r : ℕ)
    (hf : M.BandsOn s T r) :
    ∃ B, Synthesis.Bound a T (r+1) M.coefficients B := by
  obtain ⟨D,_,hd⟩ := h.improve M hs ha ht r hf
  have hi : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hi.eventually hd)
  have c (i : ℕ) := h.toRegular.mode M (nu i)
  choose A hA using fun i => isCompact_Icc.exists_bound_of_continuousOn
    ((c i).continuousOn (s := Icc a T))
  let B := fun n : ℕ => if k ≤ n then 2^(r+1)*D/Real.sqrt ((2:ℝ)^n)
    else ∑ i ∈ octave (2^n), |nu i ^ (r+1)| * A i
  have hb : Summable B := by
    apply (summable_congr_atTop (f₁ := fun n : ℕ => 2^(r+1)*D/Real.sqrt ((2:ℝ)^n))
      (g₁ := B) ?_).mp (mode_root_summable r D)
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [B,if_pos hn]
  refine ⟨B,c,hb,?_⟩
  intro n t hx
  unfold B
  split_ifs with hn
  · have hnum : ((octave (2^n)).card : ℝ) ≤ (2:ℝ)^n := by
      exact_mod_cast card_octave (2^n)
    apply hk n hn (octave (2^n)) hnum _ t hx
    intro i hi
    have he := mem_dyadic_octave.mp hi
    rw [pow_succ'] at he
    exact ⟨he.1,he.2.le⟩
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hA i t hx) (abs_nonneg _)


end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Modal.majorant
