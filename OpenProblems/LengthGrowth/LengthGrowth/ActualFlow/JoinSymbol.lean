import LengthGrowth.ActualFlow.JoinVolterra
import LengthGrowth.ActualFlow.JoinCore

/-! Pointwise identity for the jets and time derivative pasted from the
two charts, including the localized forcing term. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

def pastedJet (L x : ℝ) (p u : Fin 5 → ℂ) : Fin 5 → ℂ :=
  cutJet L x p + reverseJet (cutJet L (L-x) u)

def pastedRate (L w x : ℝ) (p u : Fin 5 → ℂ) (q v : ℂ) : ℂ :=
  (rate L w x : ℂ) * p 0 + (cutoff L x : ℂ) * q +
    (rate L w (L-x) : ℂ) * u 0 + (cutoff L (L-x) : ℂ) * v +
    (w : ℂ) * cutJet L (L-x) u 1

theorem applyJet_add (b : ℝ) (p u : Fin 5 → ℂ) :
    applyJet b (p + u) = applyJet b p + applyJet b u := by
  simp only [applyJet, Pi.add_apply]
  ring

theorem applyJet_reverse (w : ℝ) (u : Fin 5 → ℂ) :
    applyJet (-w) (reverseJet u) = applyJet 0 u + (w : ℂ) * u 1 := by
  have h := reverse_cancel w u 0
  rw [zero_add, zero_sub] at h
  apply sub_eq_iff_eq_add.mp
  rw [← neg_sub, h, neg_neg]

/-- The moving boundary drift cancels the first-order term in the
reflected chart, leaving the two cutoff errors and the core gap. -/
theorem symbol (L w x : ℝ) (p u : Fin 5 → ℂ) (q v k : ℂ) :
    pastedRate L w x p u q v - (applyJet (-w) (pastedJet L x p u) + (core L x : ℂ) * k) =
      (cutoff L x : ℂ) * (q - (applyJet (-w) p + k)) +
        (cutoff L (L-x) : ℂ) * (v - applyJet 0 u) +
        (residual L w (-w) x p + residual L w 0 (L-x) u +
          ((cutoff L x - core L x : ℝ) : ℂ) * k) := by
  rw [pastedRate, pastedJet, applyJet_add, applyJet_reverse, residual, residual,
    Complex.ofReal_sub]
  ring

variable {L x : ℝ}

theorem cutJet_out (hL : 1 ≤ L) (hx : x ≤ 11*L/20 ∨ 3*L/4 ≤ x) (p : Fin 5 → ℂ) :
    cutJet L x p = (cutoff L x : ℂ) • p := by
  have out (n : ℕ) (h : 0 < n) : cjet L x n = 0 := by
    rw [cjet, cutoff_out hL hx h, Complex.ofReal_zero]
  funext i
  fin_cases i <;> simp [cutJet, out 1 (by decide), out 2 (by decide), out 3 (by decide),
    out 4 (by decide)]

theorem cutJet_left (hL : 1 ≤ L) (hx : x ≤ 11*L/20) (p : Fin 5 → ℂ) :
    cutJet L x p = p := by
  rw [cutJet_out hL (Or.inl hx), cutoff_one hL hx, Complex.ofReal_one, one_smul]

theorem cutJet_right (hL : 1 ≤ L) (hx : 3*L/4 ≤ x) (p : Fin 5 → ℂ) :
    cutJet L x p = 0 := by
  rw [cutJet_out hL (Or.inr hx), cutoff_zero hL hx, Complex.ofReal_zero, zero_smul]

theorem pastedJet_left (hL : 1 ≤ L) (hx : x ≤ L/5) (p u : Fin 5 → ℂ) :
    pastedJet L x p u = p := by
  rw [pastedJet, cutJet_left hL (show x ≤ 11*L/20 by linarith),
    cutJet_right hL (show 3*L/4 ≤ L-x by linarith)]
  funext i
  simp [reverseJet]

theorem pastedRate_left (hL : 1 ≤ L) (hx : x ≤ L/5) (w : ℝ) (p u : Fin 5 → ℂ) (q v : ℂ) :
    pastedRate L w x p u q v = q := by
  have hl : x ≤ 11*L/20 := by linarith
  have hr : 3*L/4 ≤ L-x := by linarith
  rw [pastedRate, rate_out hL w (Or.inl hl), rate_out hL w (Or.inr hr),
    cutoff_one hL hl, cutoff_zero hL hr, cutJet_right hL hr]
  simp

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.symbol
#print axioms LengthGrowth.RotatingFront.Rows.Join.pastedJet_left
#print axioms LengthGrowth.RotatingFront.Rows.Join.pastedRate_left

