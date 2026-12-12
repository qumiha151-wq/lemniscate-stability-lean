import LengthGrowth.ActualFlow.StripBase

/-! Dropping an order, and replacing a field by an equal restriction. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

theorem Strip.down (h : Strip a T (n+1) i j f) : Strip a T n i j f := by
  induction n generalizing i j f with
  | zero => exact h.base
  | succ n ih =>
    obtain ⟨d,hd,hs⟩ := h.step
    exact Strip.of_step h.base hd (ih hs)

theorem StripZero.congr (h : StripZero a T i j f)
    (he : ∀ t ∈ Icc a T, ∀ z ∈ Icc (0:ℝ) 1, f t z = g t z) : StripZero a T i j g := by
  refine ⟨h.cont.congr (fun p hp => (he p.1 hp.1 p.2 hp.2).symm),?_,?_⟩
  · intro hi t ht
    exact (he t ht 0 (left_mem_Icc.mpr zero_le_one)).symm.trans (h.left hi t ht)
  · intro hj t ht
    exact (he t ht 1 (right_mem_Icc.mpr zero_le_one)).symm.trans (h.right hj t ht)

theorem Strip.congr (h : Strip a T n i j f)
    (he : ∀ t ∈ Icc a T, ∀ z ∈ Icc (0:ℝ) 1, f t z = g t z) : Strip a T n i j g := by
  cases n with
  | zero => exact h.base.congr he
  | succ n =>
    obtain ⟨d,hd,hs⟩ := h.step
    refine Strip.of_step (h.base.congr he) ?_ hs
    intro t ht z hz
    exact (hd t ht z hz).congr (fun y hy => (he t ht y hy).symm) (he t ht z hz).symm

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.congr
#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.down
