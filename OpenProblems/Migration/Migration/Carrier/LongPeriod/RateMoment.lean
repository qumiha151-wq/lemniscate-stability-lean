import Migration.Carrier.LongPeriod.PhysicalConvolution

/-! # A uniform multiplier bound in the long-period norms -/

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

theorem rate_moment (h : Rate c A B d) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b σ}, ∀ g : Clock A B a b σ,
      orderNorm wt j (h.multiplier g) ≤ C := by
  obtain ⟨D,p,v⟩ := h.coefficient_bound j
  refine ⟨∑' n, D * kernel n,tsum_nonneg fun _ => mul_nonneg p.le (kernel_nn _),?_⟩
  intro a b σ g
  exact (h.multiplier_norm g j).sum.tsum_le_tsum (fun n =>
    path_weight (pow_pos (wt_pos _) _).le (mul_nonneg p.le (kernel_nn n))
      (fun t => v _ (g.range _ t.property) n)) (kernel_sum.mul_left D)

theorem slow_norm (p : 0 < N) {F : Type*} [NormedAddCommGroup F] {f : ℤ → F}
    (t : OrderSum wt j f) :
    OrderSum (weight N) j f ∧ orderNorm (weight N) j f ≤ orderNorm wt j f := by
  have b (i) : weight N i ^ j * ‖f i‖ ≤ wt i ^ j * ‖f i‖ :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (weight_pos _ _).le (weight_le p i) _) (norm_nonneg _)
  have u := t.of_nonneg_of_le (fun _ =>
    mul_nonneg (pow_pos (weight_pos _ _) _).le (norm_nonneg _)) b
  exact ⟨u,u.tsum_le_tsum b t⟩

def times (f : ℤ → E) : ℤ → E := conv (fun i => ⇑(T.op (h.multiplier g i))) f

theorem times_bound [CompleteSpace E] (p : 0 < N) {f : ℤ → E} (t : OrderSum (weight N) j f) :
    (∀ q, HasSum (fun i => T.op (h.multiplier g i) (f (q-i))) (times h g T f q)) ∧
    OrderSum (weight N) j (times h g T f) ∧
    orderNorm (weight N) j (times h g T f) ≤ orderNorm wt j (h.multiplier g) *
      orderNorm (weight N) j f := by
  obtain ⟨v,w⟩ := slow_norm (f := h.multiplier g) p (h.multiplier_norm g j).sum
  obtain ⟨l,e,b⟩ := (long_weight N).conv (fun _ => norm_nonneg _) v
    (T := fun i => ⇑(T.op (h.multiplier g i))) (fun _ => T.bound _) t
  exact ⟨l,e,b.trans (mul_le_mul_of_nonneg_right w (norm_nn (long_weight _).nn _ _))⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.rate_moment
#print axioms MigrationGeometry.Carrier.LongPeriod.slow_norm
#print axioms MigrationGeometry.Carrier.LongPeriod.times_bound
