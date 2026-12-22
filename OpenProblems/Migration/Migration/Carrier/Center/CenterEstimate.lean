import Migration.Carrier.Center.CenterField

/-! # The central approximation in the same physical norms as the high-frequency approximation -/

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

theorem response_estimate (s : Scales N R η) (d : j+4 ≤ k)
    (t : Mixed wt 0 wt j x) (q : orderNorm wt k (h.multiplier g) ≤ C)
    (v : Frozen.Result D h g T 0 j L x) :
    Approx h g T N j (down N R k (Frozen.project D x))
      (response h g D S N R k x) (velocity h g D S N R k x)
      (L * mixedNorm wt 0 wt j x) (η * (price k j C * L) * mixedNorm wt 0 wt j x) := by
  have m := (solution_mixed h g D S t).1
  have w := (project_norm D t).1
  have r : j ≤ k := by omega
  obtain ⟨z,a⟩ := down_bound s r v.temporal
  obtain ⟨y,b⟩ := down_bound s d v.spatial
  have e := response_value h g D s S t k
  obtain ⟨i,u⟩ := residual h g T s d v.solves w v.temporal m v.spatial q
  refine ⟨down_evolves s k S m v.temporal (fun m l => (v.solves.1 m l).1),
    (down_bound s r m).1,z,?_,?_,i,?_⟩
  · rwa [e]
  · rw [e]
    exact (add_le_add a b).trans v.bound
  have n := (norm_nn (fun i => (wt_pos i).le) _ _).trans q
  have o := mixed_nn (fun i => (wt_pos i).le) (fun i => (wt_pos i).le)
    0 j (Frozen.derivative D h g S x)
  exact u.trans ((mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left o).trans v.bound)
    (mul_nonneg s.positive.le (price_nn j k n))).trans_eq (by ring))

theorem response_full (s : Scales N R η) (d : j+4 ≤ k)
    (t : Mixed wt 0 wt j x) (q : orderNorm wt k (h.multiplier g) ≤ C)
    (v : Frozen.Result D h g T 0 j L x) (a : BalancedRows x) :
    Approx h g T N j (down N R k x)
      (response h g D S N R k x) (velocity h g D S N R k x)
      (L * mixedNorm wt 0 wt j x) (η * (price k j C * L) * mixedNorm wt 0 wt j x) := by
  have w := response_estimate h g T D s d t q v
  rwa [a.fixed D t] at w

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.response_estimate
#print axioms MigrationGeometry.Carrier.Center.response_full
