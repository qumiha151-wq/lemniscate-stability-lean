import Migration.Carrier.Center.CenterPair

/-! # Choose the bounds before the central width and the period -/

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

theorem center_inverse (d : j+4 ≤ k) :
    ∃ L Q H : ℝ, 0 ≤ L ∧ 0 ≤ Q ∧ 0 ≤ H ∧ ∀ {N R : ℤ} {η : ℝ},
      Scales N R η → ∀ D : JacobiBasis 0, ∀ {a b σ}, ∀ g : Clock A B a b σ,
        Pair h g D N R η k j L Q H := by
  obtain ⟨C,c,v⟩ := rate_moment h k
  obtain ⟨L,H,l,m,u⟩ := Frozen.inverse_for_basis h zero_lt_one 0 j
  refine ⟨_,_,_,l,mul_nonneg (price_nn j k c) l,m,?_⟩
  intro N R η s D a b σ g
  exact paired h g D s d (v g) (u (by simp) (Or.inr rfl) D g)

theorem center_eventually (d : j+4 ≤ k) :
    ∃ L Q H : ℝ, 0 ≤ L ∧ 0 ≤ Q ∧ 0 ≤ H ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ᶠ N : ℤ in atTop,
      ∃ R, Scales N R η ∧ ∀ D : JacobiBasis 0, ∀ {a b σ}, ∀ g : Clock A B a b σ,
        Pair h g D N R η k j L Q H := by
  obtain ⟨L,Q,H,l,q,t,u⟩ := center_inverse h d
  refine ⟨L,Q,H,l,q,t,fun η e v => ?_⟩
  filter_upwards [scales_eventually e v] with N s
  exact ⟨_,s,u s⟩

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.center_inverse
#print axioms MigrationGeometry.Carrier.Center.center_eventually
