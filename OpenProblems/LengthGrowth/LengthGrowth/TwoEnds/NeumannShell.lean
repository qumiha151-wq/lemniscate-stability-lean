import LengthGrowth.TwoEnds.NeumannFlow

/-! # Partition of positive integer multiples of pi into dyadic frequency intervals -/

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


def nu (i : ℕ) : ℝ := ((i:ℝ)+1)*π

theorem nu_ge (i : ℕ) : 1 ≤ nu i := by
  unfold nu
  nlinarith [Real.two_le_pi,show (0:ℝ) ≤ i by positivity]

theorem nu_sin (i : ℕ) : sin (nu i) = 0 := by
  simpa only [Nat.cast_succ,nu] using Real.sin_nat_mul_pi (i+1)

theorem nu_injective : Function.Injective nu := by
  intro i j h
  unfold nu at h
  exact_mod_cast add_right_cancel (mul_right_cancel₀ Real.pi_pos.ne' h)

def octave (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i => (N:ℝ) ≤ nu i ∧ nu i < 2*(N:ℝ)

theorem mem_octave {i N : ℕ} :
    i ∈ octave N ↔ (N:ℝ) ≤ nu i ∧ nu i < 2*(N:ℝ) := by
  rw [octave,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hp : 2*(i:ℝ) ≤ nu i := by
    unfold nu
    linarith [mul_le_mul_of_nonneg_left Real.two_le_pi (show 0 ≤ (i:ℝ) + 1 by positivity)]
  exact_mod_cast (show (i:ℝ) < N by linarith [h.2])

theorem card_octave (N : ℕ) : (octave N).card ≤ N :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)

theorem mem_dyadic_octave {i n : ℕ} :
    i ∈ octave (2^n) ↔ (2:ℝ)^n ≤ nu i ∧ nu i < (2:ℝ)^(n+1) := by
  rw [mem_octave,Nat.cast_pow,Nat.cast_ofNat,pow_succ']

theorem unique_octave (i : ℕ) : ∃! n : ℕ, i ∈ octave (2^n) := by
  obtain ⟨n,hn⟩ := exists_nat_pow_near (nu_ge i) (by norm_num : (1:ℝ) < 2)
  refine ⟨n,mem_dyadic_octave.mpr hn,?_⟩
  intro m hm
  obtain ⟨hl,hu⟩ := mem_dyadic_octave.mp hm
  apply le_antisymm
  · by_contra! h
    exact hn.2.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans hl)
  · by_contra! h
    exact hu.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans hn.1)

theorem group_hasSum {f : ℕ → ℝ} (hf : Summable f) :
    HasSum (fun n : ℕ => ∑ i ∈ octave (2^n), f i) (∑' i, f i) := by
  let band := fun i => (unique_octave i).exists.choose
  have hb (i : ℕ) : i ∈ octave (2^(band i)) := (unique_octave i).exists.choose_spec
  refine (hf.hasSum.tsum_fiberwise band).congr_fun ?_
  intro n
  have he : band ⁻¹' {n} = (octave (2^n) : Set ℕ) := by
    ext i
    change band i = n ↔ i ∈ octave (2^n)
    exact ⟨fun h => h ▸ hb i,fun h => (unique_octave i).unique (hb i) h⟩
  rw [he,Finset.tsum_subtype']


end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.group_hasSum
