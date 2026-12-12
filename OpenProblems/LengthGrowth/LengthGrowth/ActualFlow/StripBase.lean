import LengthGrowth.ActualFlow.ModeOutcome

/-! Finite-order spatial regularity with the two endpoint conditions
needed for integration by parts. Each true bit means a zero value.
Differentiation toggles both bits. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

structure StripZero (a T : ℝ) (i j : Bool) (f : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry f) (Icc a T ×ˢ Icc (0:ℝ) 1)
  left : i = true → ∀ t ∈ Icc a T, f t 0 = 0
  right : j = true → ∀ t ∈ Icc a T, f t 1 = 0

def StripLink (a T : ℝ) (f g : ℝ → ℝ → ℝ) :=
  ∀ t ∈ Icc a T, ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt (f t) (g t z) (Icc 0 1) z

def Strip (a T : ℝ) : ℕ → Bool → Bool → (ℝ → ℝ → ℝ) → Prop
  | 0, i, j, f => StripZero a T i j f
  | n+1, i, j, f => StripZero a T i j f ∧
      ∃ g, StripLink a T f g ∧ Strip a T n (!i) (!j) g

theorem Strip.base (h : Strip a T n i j f) : StripZero a T i j f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Strip.step (h : Strip a T (n+1) i j f) :
    ∃ g, StripLink a T f g ∧ Strip a T n (!i) (!j) g := h.2

theorem Strip.of_step (h : StripZero a T i j f) (d : StripLink a T f g)
    (hg : Strip a T n (!i) (!j) g) : Strip a T (n+1) i j f :=
  ⟨h,g,d,hg⟩

theorem StripZero.slice (h : StripZero a T i j f) {t : ℝ} (h₀ : t ∈ Icc a T) :
    ContinuousOn (f t) (Icc (0:ℝ) 1) :=
  h.cont.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
    (fun _ hx => ⟨h₀,hx⟩)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.step
