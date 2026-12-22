import Migration.Carrier.LongPeriod.RateMoment

/-! # Restrict a solved cell equation with a slow multiplying rate -/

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
variable [CompleteSpace E] {f z : ℤ → ℤ → E} {y : ℤ → ℤ → Paths a b}

theorem jacobi_mixed {ξ : ℝ} (p : |ξ| ≤ 1) (s : Mixed wt k wt (j+4) f) :
    Mixed wt k wt j (Frozen.jacobi ξ ∘ f) := by
  obtain ⟨D⟩ := jacobi_basis p
  apply (s.bound (w := wt) (m := j) (y := Frozen.jacobi ξ ∘ f)
    (C := cellCost jacU jacV j * (2 * cellCost jacU jacV (j+4)))
    (fun i => (wt_pos i).le) (fun i => (wt_pos i).le) _).1
  intro i e
  rw [mul_assoc]
  exact (Frozen.jacobi_bound D p e).2

omit [CompleteSpace E] in
theorem rate_bounded (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S) (i : ℤ) (x : E) :
    ‖T.op (h.multiplier g i) x‖ ≤ (∑' m, ‖h.multiplier g m‖) * ‖x‖ :=
  (T.bound _ _).trans (mul_le_mul_of_nonneg_right
    ((h.multiplier_sum g).le_tsum _ (fun _ _ => norm_nonneg _)) (norm_nonneg _))

theorem cell_product (N r : ℤ) {ξ : ℝ} (p : |ξ| ≤ 1)
    (e : Frozen.Equation h g T ξ f y z)
    (s : Mixed wt k wt j f) (t : Mixed wt k wt j z)
    (v : Mixed wt k wt (j+4) (Frozen.pathValue S y)) (q : ℤ) :
    HasSum (fun i => T.op (h.multiplier g i)
        (fold N r (Frozen.jacobi ξ ∘ Frozen.pathValue S y) (q-i)))
      (fold N r f q - fold N r z q) :=
  line_difference N r (jacobi_mixed p v) (rate_bounded h g T) s t (fun _ _ => (e.1 _ _).2) q

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.jacobi_mixed
#print axioms MigrationGeometry.Carrier.LongPeriod.cell_product
