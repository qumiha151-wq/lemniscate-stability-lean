import Migration.Carrier.Center.CentralCost

/-! # A width-proportional physical residual without a second cutoff -/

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

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem order_add {w : ℤ → ℝ} (p : Weight w) {f g : ℤ → E}
    (a : OrderSum w j f) (b : OrderSum w j g) :
    OrderSum w j (f+g) ∧ orderNorm w j (f+g) ≤ orderNorm w j f + orderNorm w j g := by
  have d (i) : w i^j * ‖(f+g) i‖ ≤ w i^j * ‖f i‖ + w i^j * ‖g i‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg (p.nn _) _)
  have z := a.hasSum.add b.hasSum
  have t := z.summable.of_nonneg_of_le (fun i =>
    mul_nonneg (pow_nonneg (p.nn _) _) (norm_nonneg _)) d
  exact ⟨t,hasSum_le d t.hasSum z⟩

def price (k j : ℕ) (C : ℝ) := k * C * jacCost j + C * mom shiftKernel j

theorem residual (s : Scales N R η) (d : j+4 ≤ k)
    (e : Frozen.Equation h g T 0 u y z) (a : Mixed wt 0 wt j u)
    (b : Mixed wt 0 wt j z) (t : Mixed wt 0 wt j y)
    (v : Mixed wt 0 wt (j+4) (Frozen.pathValue S y))
    {C : ℝ} (q : orderNorm wt k (h.multiplier g) ≤ C) :
    OrderSum (weight N) j (lhs h g T N (down N R k y) (down N R k z) - down N R k u) ∧
    orderNorm (weight N) j (lhs h g T N (down N R k y) (down N R k z) - down N R k u) ≤
      η * price k j C * mixedNorm wt 0 wt (j+4) (Frozen.pathValue S y) := by
  rw [identity h g T s d e a b t v]
  have r : j ≤ k := by omega
  obtain ⟨l,o⟩ := jacobi_zero v
  obtain ⟨w,m⟩ := delta_bound h g T s r l
  have q' := ((order_lower wt_one r (h.multiplier_norm g k).sum).2).trans q
  obtain ⟨d',n⟩ := phase_bound h g T s d v q'
  obtain ⟨f,p⟩ := order_add (long_weight _) w d'
  have u' := s.positive
  have nn := (norm_nn (fun i => (wt_pos i).le) _ _).trans q
  have h' := m.trans (mul_le_mul (mul_le_mul_of_nonneg_left q
    (show 0 ≤ (k:ℝ) * η by positivity)) o
    (mixed_nn (fun i => (wt_pos i).le) (fun i => (wt_pos i).le) _ _ _) (by positivity))
  exact ⟨f,p.trans ((add_le_add h' n).trans_eq (by unfold price; ring))⟩

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.residual
#print axioms MigrationGeometry.Carrier.Center.order_add
