import LengthGrowth.ActualFlow.TimeBase
import LengthGrowth.ActualFlow.StripDeriv

/-! Successive spatial derivatives with a common order of time
regularity. Spatial links are one-sided at the two endpoints. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

def ZLink (f g : ℝ → ℝ → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt (f t) (g t z) (Icc 0 1) z

def Ladder (n : ℕ) : ℕ → (ℝ → ℝ → ℝ) → Prop
  | 0, f => TimeReg n f
  | k+1, f => TimeReg n f ∧ ∃ g, ZLink f g ∧ Ladder n k g

namespace Ladder
variable {n k : ℕ} {f g : ℝ → ℝ → ℝ}

theorem base (h : Ladder n k f) : TimeReg n f := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem step (h : Ladder n (k+1) f) :
    ∃ g, ZLink f g ∧ Ladder n k g := h.2

theorem of_step (hf : TimeReg n f) (hd : ZLink f g) (hg : Ladder n k g) :
    Ladder n (k+1) f := ⟨hf,g,hd,hg⟩

theorem down (h : Ladder n (k+1) f) : Ladder n k f := by
  induction k generalizing f with
  | zero => exact h.base
  | succ k ih =>
    obtain ⟨d,hd,hs⟩ := h.step
    exact of_step h.base hd (ih hs)

theorem congr (h : Ladder n k f)
    (he : ∀ t, 0 < t → ∀ z ∈ Icc (0:ℝ) 1, f t z = g t z) : Ladder n k g := by
  cases k with
  | zero => exact h.base.congr he
  | succ k =>
    obtain ⟨d,hd,hs⟩ := h.step
    refine of_step (h.base.congr he) ?_ hs
    exact fun t ht z hz => (hd t ht z hz).congr (fun y hy => (he t ht y hy).symm)
      (he t ht z hz).symm

theorem of_jets (hw : ∀ i, TimeReg n (stripJet f i))
    (hd : ∀ i, ZLink (stripJet f i) (stripJet f (i+1))) (k : ℕ) : Ladder n k f := by
  have hs (i : ℕ) : Ladder n k (stripJet f i) := by
    induction k generalizing i with
    | zero => exact hw i
    | succ k ih => exact of_step (hw i) (hd i) (ih (i+1))
  simpa only [stripJet_zero] using hs 0

private theorem shifted_jet (i : ℕ) (h : Ladder n k (stripJet f i)) :
    TimeReg n (stripJet f (i+k)) := by
  induction k generalizing i with
  | zero => exact h.base
  | succ k ih =>
    obtain ⟨d,hd,hs⟩ := h.step
    rw [show i+(k+1) = i+1+k by omega]
    apply ih (i+1) (hs.congr ?_)
    intro t ht z hz
    rw [stripJet,iteratedDerivWithin_succ]
    exact ((hd t ht z hz).derivWithin (uniqueDiffOn_Icc_zero_one z hz)).symm

theorem jet (h : Ladder n k f) : TimeReg n (stripJet f k) := by
  have hf : Ladder n k (stripJet f 0) := by rw [stripJet_zero]; exact h
  simpa only [Nat.zero_add] using shifted_jet 0 hf

#print axioms base
#print axioms step
#print axioms of_step
#print axioms down
#print axioms congr
#print axioms of_jets
#print axioms jet

end Ladder
end LengthGrowth.RotatingFront.Rows.Join
