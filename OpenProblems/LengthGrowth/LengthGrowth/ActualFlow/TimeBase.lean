import LengthGrowth.ActualFlow.ArcBalance

/-! Time derivatives on positive strips. Continuity in both variables
is required at every order. The time variable ranges through an open
half-line, while both spatial endpoints are retained. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

def TimeReg : ℕ → (ℝ → ℝ → ℝ) → Prop
  | 0, f => ArcLocal f
  | n+1, f => ArcLocal f ∧ ∃ g : ℝ → ℝ → ℝ,
      (∀ t, 0 < t → ∀ z ∈ Icc (0:ℝ) 1, HasDerivAt (fun r => f r z) (g t z) t) ∧
      TimeReg n g

variable {n m : ℕ} {f g : ℝ → ℝ → ℝ}

theorem TimeReg.base (h : TimeReg n f) : ArcLocal f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem TimeReg.of_base (h : ArcLocal f) : TimeReg 0 f := h

theorem TimeReg.step (h : TimeReg (n+1) f) :
    ∃ g : ℝ → ℝ → ℝ,
      (∀ t, 0 < t → ∀ z ∈ Icc (0:ℝ) 1, HasDerivAt (fun r => f r z) (g t z) t) ∧
      TimeReg n g := h.2

theorem TimeReg.of_step (hf : ArcLocal f)
    (hd : ∀ t, 0 < t → ∀ z ∈ Icc (0:ℝ) 1, HasDerivAt (fun r => f r z) (g t z) t)
    (hg : TimeReg n g) : TimeReg (n+1) f :=
  ⟨hf,g,hd,hg⟩

theorem TimeReg.down (h : TimeReg (n+1) f) : TimeReg n f := by
  induction n generalizing f with
  | zero => exact h.base
  | succ n ih =>
    obtain ⟨g,hd,hg⟩ := h.step
    exact TimeReg.of_step h.base hd (ih hg)

theorem TimeReg.mono (h : TimeReg n f) (hm : m ≤ n) : TimeReg m f := by
  induction n with
  | zero => simpa only [Nat.eq_zero_of_le_zero hm] using h
  | succ n ih =>
    rcases eq_or_lt_of_le hm with he|hl
    · rw [he]
      exact h
    exact ih h.down (Nat.le_of_lt_succ hl)

theorem TimeReg.congr (h : TimeReg n f)
    (he : ∀ t, 0 < t → ∀ z ∈ Icc (0:ℝ) 1, f t z = g t z) : TimeReg n g := by
  have hg : ArcLocal g := by
    intro a T ha hT
    exact (h.base ha hT).congr (fun p hp => (he p.1 (ha.trans_le hp.1.1) p.2 hp.2).symm)
  cases n with
  | zero => exact hg
  | succ n =>
    obtain ⟨d,hd,hk⟩ := h.step
    refine TimeReg.of_step hg ?_ hk
    intro t ht z hz
    apply (hd t ht z hz).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with r hr using (he r hr z hz).symm

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.base
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.of_base
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.step
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.of_step
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.down
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.mono
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.congr
