import LengthGrowth.ActualFlow.TimeMixedBase
import LengthGrowth.ActualFlow.TimePrimitive

/-! Arbitrary mixed derivatives of the length and the curvature.
Spatial integration in the drift and evaluation at the endpoint
preserve the time order, closing the induction without losing any
spatial derivatives. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 500000

namespace Ladder

variable {n k : ℕ} {f : ℝ → ℝ → ℝ}

theorem pow (h : Ladder n k f) (m : ℕ) : Ladder n k (fun t z => (f t z)^m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact Ladder.const n k 1
  | succ m ih =>
    simp only [pow_succ]
    exact ih.mul h

theorem div_const (h : Ladder n k f) (c : ℝ) : Ladder n k (fun t z => f t z / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul (Ladder.const n k c⁻¹)

end Ladder

namespace UnitFlow

variable {n : ℕ} {R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω l W Q)
include h

theorem mixed_inv (hl : TimeReg n (fun t _ => l t)) (k : ℕ) :
    Ladder n k (fun t _ => (l t)⁻¹) := by
  apply Ladder.uniform (l := fun t => (l t)⁻¹)
  exact hl.inv fun t _ _ _ => zero_lt_one.trans_le (h.lower t)

theorem drift_ladder (hl : TimeReg n (fun t _ => l t))
    (hw : ∀ i, TimeReg n (stripJet (fun r => W r 0) i)) (k : ℕ) :
    Ladder n k (fun t => fixedDrift (l t) (W t)) := by
  have hu := h.mixed_field hw k
  have hp := (h.mixed_inv hl k).mul (h.mixed_slope hw k)
  have hd := (hp.pow 2).add (((Ladder.const n k 1).sub (hu.pow 4)).div_const 2)
  exact (hu.neg.mul hp).add ((Ladder.uniform hl k).mul hd.primitive)

theorem arcA_ladder (hl : TimeReg n (fun t _ => l t))
    (hw : ∀ i, TimeReg n (stripJet (fun r => W r 0) i)) (k : ℕ) :
    Ladder n k (arcA l W) := by
  have hd := h.drift_ladder hl hw k
  exact hd.sub ((Ladder.coord n k).mul hd.one)

theorem rhs_ladder (hl : TimeReg n (fun t _ => l t))
    (hw : ∀ i, TimeReg n (stripJet (fun r => W r 0) i)) (k : ℕ) :
    Ladder n k (stripRhs l W) := by
  have hi := h.mixed_inv hl k
  have hu := h.mixed_field hw k
  have hp := hi.mul (h.mixed_slope hw k)
  have hq := (hi.pow 2).mul (Ladder.shift (h.mixed_field hw) 2 k)
  have hs := (hi.pow 4).neg.mul (Ladder.shift (h.mixed_field hw) 4 k)
  have h₁ := ((Ladder.const n k (-(5/2))).mul (hu.pow 2)).mul hq
  have h₂ := ((Ladder.const n k 3).mul hu).mul (hp.pow 2)
  have h₃ := (Ladder.const n k (1/2)).mul (hu.pow 5)
  have h₄ := (Ladder.const n k (1/2)).mul hu
  have h₅ := (h.arcA_ladder hl hw k).mul hp
  exact hs.add ((((h₁.sub h₂).sub h₃).add h₄).add h₅)

theorem mixed_reg (n : ℕ) :
    TimeReg n (fun t _ => l t) ∧ ∀ i, TimeReg n (stripJet (fun r => W r 0) i) := by
  induction n with
  | zero => exact h.mixed_zero
  | succ n ih =>
    obtain ⟨hl,hw⟩ := ih
    exact h.mixed_step (h.drift_ladder hl hw 0).one.base (h.rhs_ladder hl hw)

#print axioms Ladder.pow
#print axioms Ladder.div_const
#print axioms mixed_inv
#print axioms drift_ladder
#print axioms arcA_ladder
#print axioms rhs_ladder
#print axioms mixed_reg

end UnitFlow
end LengthGrowth.RotatingFront.Rows.Join
