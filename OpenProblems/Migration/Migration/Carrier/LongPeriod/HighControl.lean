import Migration.Carrier.LongPeriod.HighSolution

/-! # The full high input has inverse-period residual, uniformly over its number of residues -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {A B d a b σ : ℝ} {c : ℝ × ℝ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
variable {η L Q H : ℝ}
variable (D : Bases N η) [CompleteSpace E] {f : ℤ → E}

omit [CompleteSpace E] in
theorem Approx.enlarge {Y : ℤ → Paths a b} {Z : ℤ → E} {l q : ℝ}
    (v : Approx h g T N j f Y Z L Q) (u : L ≤ l) (b : Q ≤ q) :
    Approx h g T N j f Y Z l q :=
  ⟨v.time,v.continuous,v.temporal,v.spatial,v.bound.trans u,v.residual,v.small.trans b⟩

theorem high_control (p : 0 < N) (l : 0 ≤ L) (m : 0 ≤ Q)
    (d : ∀ i, Bound h g (D i) S T j L Q) (s : OrderSum (weight N) j f) :
    Approx h g T N j (high N η f) (answer h g D S f) (rateAnswer h g D S f)
      (L * 2^j * orderNorm (weight N) j f)
      ((N:ℝ)⁻¹ * (Q * 2^j) * orderNorm (weight N) j f) := by
  obtain ⟨a,b⟩ := slice_norm p η s
  have u := approx_finite h g T p (fun i => d i (a i))
  rw [high_sum p,← Finset.mul_sum,← Finset.mul_sum] at u
  apply u.enlarge h g T
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left b l
  rw [← mul_assoc _ Q, mul_assoc _ (2^j)]
  exact mul_le_mul_of_nonneg_left b (mul_nonneg (by positivity) m)

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.high_control
