import Migration.Carrier.Center.SmoothingOrders

/-! # A single error term for commutation with any bounded family of coefficient maps -/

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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {P : ℤ → E →L[ℂ] F} {M : ℤ → ℝ}

def smooth (R : ℤ) (k : ℕ) (f : ℤ → E) (n : ℤ) := (taper R k n:ℂ) • f n

def change (R : ℤ) (k : ℕ) (P : ℤ → E →L[ℂ] F) (f : ℤ → E) (i n : ℤ) :=
  ((taper R k (n-i) - taper R k n:ℝ):ℂ) • P i (f (n-i))

theorem single_change (s : Scales N R η) (d : j ≤ k)
    (w : ∀ i z, ‖P i z‖ ≤ M i * ‖z‖) (f : ℤ → E) (i n : ℤ) :
    weight N n ^ j * ‖change R k P f i n‖ ≤
      (k * η * (wt i ^ k * M i)) * (wt (n-i)^0 * ‖f (n-i)‖) := by
  have a := s.commutator d n (n-i)
  rw [sub_sub_cancel] at a
  rw [change,norm_smul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc,pow_zero,one_mul]
  have t := s.positive
  have v := wt_pos i
  exact (mul_le_mul a (w i (f (n-i))) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem one_change (s : Scales N R η) (d : j ≤ k)
    (w : ∀ i z, ‖P i z‖ ≤ M i * ‖z‖) (a : OrderSum wt 0 f) (i : ℤ) :
    OrderSum (weight N) j (change R k P f i) ∧
    orderNorm (weight N) j (change R k P f i) ≤
      (k * η * (wt i ^ k * M i)) * orderNorm wt 0 f := by
  have t : OrderSum (weight N) 0 f := by simpa [OrderSum] using a
  rw [show orderNorm wt 0 f = orderNorm (weight N) 0 f by simp [orderNorm]]
  apply shifted_control (long_weight N) t i
  intro n
  simpa only [pow_zero] using single_change s d w f i n

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.single_change
#print axioms MigrationGeometry.Carrier.Center.one_change
