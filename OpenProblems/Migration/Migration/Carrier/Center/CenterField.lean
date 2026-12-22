import Migration.Carrier.Center.TranslationFree

/-! # The smoothed cell response on the long circle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {x : ℤ → ℤ → E}
variable [NormedSpace ℂ E]
variable [CompleteSpace E]
variable {A B d a b σ : ℝ} {c : ℝ × ℝ → ℝ} {S : Scale a b E}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
  {y : ℤ → ℤ → Paths a b} {z u : ℤ → ℤ → E}
variable (D : JacobiBasis 0) {L Q H C : ℝ}

def response (U : Scale a b E) (N R : ℤ) (k : ℕ) (x : ℤ → ℤ → E) :=
  down N R k (Frozen.solution D h g U x)

def velocity (U : Scale a b E) (N R : ℤ) (k : ℕ) (x : ℤ → ℤ → E) :=
  down N R k (Frozen.derivative D h g U x)

theorem solution_mixed (U : Scale a b E) (t : Mixed wt 0 wt j x) :
    Mixed wt 0 wt j (Frozen.solution D h g U x) ∧
    Mixed wt 0 wt j (Frozen.derivative D h g U x) := by
  obtain ⟨_,_,r⟩ := h.uniform (I := D.I) 0
  have a := (Frozen.resolve_bound D (by simp) t).1
  have l (i) : 0 < (eig ∘ D.μ) i := eig_pos _
  exact ⟨(Frozen.restore_bound D (by simp) ((r g D.μ).cont U l a)).1,
    (Frozen.restore_bound D (by simp) ((r g D.μ).speed U l a).1).1⟩

theorem price_nn (j k : ℕ) (v : 0 ≤ C) : 0 ≤ price k j C :=
  add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) v) (jacCost_pos j).le)
    (mul_nonneg v (shift_major _).nonneg)

theorem response_value (s : Scales N R η) (U : Scale a b E)
    (t : Mixed wt 0 wt j x) (k : ℕ) :
    U.out ∘ response h g D U N R k x =
      down N R k (Frozen.pathValue U (Frozen.solution D h g U x)) :=
  down_map s k (solution_mixed h g D U t).1 U.out

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.solution_mixed
#print axioms MigrationGeometry.Carrier.Center.price_nn
#print axioms MigrationGeometry.Carrier.Center.response_value
