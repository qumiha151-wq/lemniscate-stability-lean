import Migration.Carrier.Evolution.EntrySolution

/-! # An absolute Fourier envelope for both time-space operator norms and the trace improvement -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}

structure TimeBounds (d ν a b R : ℝ) (T : Data a b →L[ℂ] Paths a b) : Prop where
  point : ∀ x, ‖T x‖ ≤ R * ‖x‖
  uniform : ∀ y, d*|ν| * ‖T (incl a b y)‖ ≤ R * ‖y‖
  mass : ∀ x, d*|ν| * ‖incl a b (T x)‖ ≤ R * ‖x‖
  zero : ∀ l : a ≤ b, ∀ x, T x ⟨start ν a b,start_in ν l⟩ = 0

theorem KernelBound.both {R : ℝ} {L : ℝ → ℝ → ℂ}
    (u : KernelBound d ν a b R L) (l : a ≤ b) :
    TimeBounds d ν a b R (solveTime l u.cont (start ν a b)) :=
  ⟨u.solve_point l,u.solve_sup l,u.solve_mass l,fun _ => u.solve_start l⟩

theorem Rate.common (h : Rate c A B d) (k : ℕ) :
    ∃ M, Majorant k M ∧ ∀ {a b σ}, ∀ g : Clock A B a b σ, ∀ ν n,
      TimeBounds d ν a b (M n) (h.entry g ν n) ∧
      TimeBounds d ν a b (M n) (h.productEntry g ν n) := by
  obtain ⟨M,j,u⟩ := h.envelope k
  refine ⟨M,j,?_⟩
  intro a b σ g ν n
  exact ⟨(u g ν n).1.both g.le,(u g ν n).2.both g.le⟩

theorem TimeBounds.gain {R δ : ℝ} {T : Data a b →L[ℂ] Paths a b}
    (u : TimeBounds d ν a b R T) (h : 0 < d) (p : 0 < δ) (w : δ ≤ |ν|) :
    (∀ x, eig ν ^ 4 * ‖incl a b (T x)‖ ≤ cost4 d δ * R * ‖x‖) ∧
    (∀ y, eig ν ^ 4 * ‖T (incl a b y)‖ ≤ cost4 d δ * R * ‖y‖) :=
  ⟨fun x => gain_fourth_le h p w (norm_nonneg _) (u.mass x),
    fun y => gain_fourth_le h p w (norm_nonneg _) (u.uniform y)⟩

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.common
#print axioms MigrationGeometry.Carrier.Evolution.TimeBounds.gain
