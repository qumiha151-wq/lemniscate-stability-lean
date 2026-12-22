import Migration.Carrier.Center.CenterEstimate

/-! # The common smoothing preserves complex linearity and compatibility -/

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

theorem down_linear (s : Scales N R η) (k : ℕ) (a : Mixed wt 0 wt j x)
    (b : Mixed wt 0 wt j u) (z : ℂ) :
    down N R k (z • x + u) = z • down N R k x + down N R k u := by
  have e : scale (taper R k) (z • x + u) =
      z • scale (taper R k) x + scale (taper R k) u := by
    funext m
    simp only [scale,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm _ z]
  unfold down
  rw [e,line_linear N 0 (scaled s k a) (scaled s k b)]

def Linear (S : Scale a b E) (N R : ℤ) (k j : ℕ) :=
  ∀ {x u : ℤ → ℤ → E}, Mixed wt 0 wt j x → Mixed wt 0 wt j u → ∀ z : ℂ,
    response h g D S N R k (z • x + u) =
      z • response h g D S N R k x + response h g D S N R k u ∧
    velocity h g D S N R k (z • x + u) =
      z • velocity h g D S N R k x + velocity h g D S N R k u

theorem response_linear (s : Scales N R η) (U : Scale a b E) (k j : ℕ) :
    Linear h g D U N R k j := by
  intro x u a b z
  obtain ⟨r,t⟩ := Frozen.linear D h g U (by simp) a b z
  obtain ⟨v,e⟩ := solution_mixed h g D U a
  obtain ⟨w,l⟩ := solution_mixed h g D U b
  unfold response velocity
  rw [r,t]
  exact ⟨down_linear s k v w z,down_linear s k e l z⟩

theorem response_common (s : Scales N R η) (k : ℕ) {x : ℤ → ℤ → Paths a b}
    (t : Mixed wt 0 wt j x) :
    response h g D (supScale a b) N R k x =
      response h g D (massScale a b) N R k (fun n => incl a b ∘ x n) ∧
    incl a b ∘ velocity h g D (supScale a b) N R k x =
      velocity h g D (massScale a b) N R k (fun n => incl a b ∘ x n) := by
  obtain ⟨v,w⟩ := Frozen.continuous_agreement D h g (by simp) t
  unfold response velocity
  rw [v,← w]
  exact ⟨rfl,down_map s k (solution_mixed h g D (supScale a b) t).2 _⟩

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.response_common
#print axioms MigrationGeometry.Carrier.Center.response_linear
