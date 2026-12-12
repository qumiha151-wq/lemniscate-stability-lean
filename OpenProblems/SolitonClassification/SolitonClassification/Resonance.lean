import SolitonClassification.CoprimeCosine

noncomputable section
open Finset
namespace ClosedSimilarity.SlowStress

/-- Leading coefficients of the exponential recursion with its phase
retained. The index of x starts at zero, so x k represents mode k+1. -/
structure Resonance (N : ℕ) (C : ℂ) (d : ℕ → ℝ) (x : ℕ → ℂ) : Prop where
  init : x 0 = 1
  den : ∀ j < N, 0 < d j ∧ d j ≤ 4
  step : ∀ k < N, (↑(k+1:ℕ) : ℂ) * x (k+1) =
    C * ∑ j ∈ range (k+1), (↑(j+1:ℕ) : ℂ) / (d j:ℂ) * x j * x (k-j)

namespace Resonance
variable {N : ℕ} {C : ℂ} {d : ℕ → ℝ} {x : ℕ → ℂ} (h : Resonance N C d x)
include h

/-- Every monomial of a given order has exactly the same complex
phase. All terms therefore contribute to a uniform lower bound. -/
theorem factor (l : ℕ) (hl : l ≤ N) :
    ∃ r : ℝ, (1/4:ℝ)^l ≤ r ∧ x l = C^l * (r:ℂ) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    cases l with
    | zero => exact ⟨1,by simp,by simp [h.init]⟩
    | succ k =>
      have hk : k < N := hl
      choose! r hr er using fun j (hj : j < k+1) => ih j hj (by omega)
      let w (j : ℕ) : ℝ := (↑(j+1:ℕ):ℝ) / d j * r j * r (k-j)
      have lower (j : ℕ) (hj : j ∈ range (k+1)) : (1/4:ℝ)^(k+1) ≤ w j := by
        have a := mem_range.mp hj
        have b : k-j < k+1 := by omega
        obtain ⟨p,q⟩ := h.den j (by omega)
        have one : (1:ℝ) ≤ ↑(j+1:ℕ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
        have wd : (1:ℝ)/4 ≤ (↑(j+1:ℕ):ℝ) / d j := by
          exact (div_le_div_of_nonneg_left (by norm_num) p q).trans
            (div_le_div_of_nonneg_right one p.le)
        calc
          _ = (1/4:ℝ)*(1/4:ℝ)^j*(1/4:ℝ)^(k-j) := by
            rw [←pow_succ',←pow_add,show j+1+(k-j)=k+1 by omega]
          _ ≤ _ := mul_le_mul (mul_le_mul wd (hr j a) (by positivity)
              (by positivity)) (hr _ b) (by positivity)
              (mul_nonneg (by positivity) (le_trans (by positivity) (hr j a)))
      have phase (j : ℕ) (hj : j ∈ range (k+1)) :
          (↑(j+1:ℕ):ℂ) / (d j:ℂ) * x j * x (k-j) = C^k * (w j:ℂ) := by
        have a := mem_range.mp hj
        rw [er j a,er (k-j) (by omega)]
        have e : C^j*C^(k-j) = C^k := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
        unfold w
        push_cast
        linear_combination ((j+1:ℂ)/(d j:ℂ) * (r j:ℂ) * (r (k-j):ℂ)) * e
      let y := ∑ j ∈ range (k+1), w j
      refine ⟨y/↑(k+1:ℕ),?_,?_⟩
      · apply (le_div_iff₀ (by positivity : 0 < (↑(k+1:ℕ):ℝ))).mpr
        rw [mul_comm]
        simpa only [sum_const,card_range,nsmul_eq_mul] using
          (sum_le_sum lower)
      · have hne : (↑(k+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        apply mul_left_cancel₀ hne
        rw [h.step k hk,sum_congr rfl phase,← mul_sum,pow_succ']
        unfold y
        push_cast at hne ⊢
        field_simp

theorem magnitude (l : ℕ) (hl : l ≤ N) : (‖C‖/4)^l ≤ ‖x l‖ := by
  obtain ⟨r,hr,e⟩ := h.factor l hl
  have hp : 0 ≤ r := le_trans (by positivity) hr
  rw [e,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp,
    show ‖C‖/4=‖C‖*(1/4) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

end Resonance
/-- Resonance after the last of n passages. No choice of primitive
residue class can reduce the modulus below the displayed bound. -/
theorem resonant_mode (m n : ℕ) (_hn : 0 < n) (cop : m.Coprime n)
    (C : ℂ) (x : ℕ → ℂ) (init : x 0 = 1)
    (step : ∀ k < n-1, (↑(k+1:ℕ) : ℂ) * x (k+1) =
      C * ∑ j ∈ range (k+1), (↑(j+1:ℕ) : ℂ) /
        ((2 - 2 * Real.cos (2 * Real.pi * m * ↑(j+1:ℕ) / n) : ℝ):ℂ) * x j * x (k-j)) :
    (‖C‖/4)^(n-1) ≤ ‖x (n-1)‖ := by
  let d (j : ℕ) := 2 - 2 * Real.cos (2 * Real.pi * m * ↑(j+1:ℕ) / n)
  have h : Resonance (n-1) C d x :=
    ⟨init,fun j hj => coprime_cosine m n (j+1) cop (by omega) (by omega),step⟩
  exact h.magnitude _ le_rfl
end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.resonant_mode
