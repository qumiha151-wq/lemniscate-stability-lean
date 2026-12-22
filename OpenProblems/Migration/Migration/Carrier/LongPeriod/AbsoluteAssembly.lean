import Migration.Carrier.LongPeriod.FiniteAssembly

/-! # Assemble any family with summable weighted norms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {η ρ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E}
variable {I : Type*} {w : ℤ → ℝ} {x : I → ℤ → E}

theorem absolute_columns (p : Weight w) (s : ∀ i, OrderSum w j (x i))
    (t : Summable fun i => orderNorm w j (x i)) :
    (∀ n, Summable (fun i => ‖x i n‖)) ∧
    HasSum (fun n => w n ^ j * (∑' i, ‖x i n‖)) (∑' i, orderNorm w j (x i)) := by
  have e : Mixed (fun _ => 1) 0 w j x :=
    ⟨s,by simpa only [pow_zero,one_mul] using t⟩
  have u (n) := zero_lt_one.trans_le (p.one n)
  have v := e.flip (fun _ => zero_lt_one) u
  have h := e.flip_norm (fun _ => zero_lt_one) u
  have z : HasSum (fun n => w n ^ j * orderNorm (fun _ => 1) 0 (Function.swap x n))
      (mixedNorm (fun _ => 1) 0 w j x) :=
    h ▸ v.total.hasSum
  constructor
  · intro n
    simpa only [OrderSum,pow_zero,one_mul,Function.swap] using v.row n
  simpa only [mixedNorm,orderNorm,pow_zero,one_mul,Function.swap] using z

theorem order_series [CompleteSpace E] (p : Weight w) (s : ∀ i, OrderSum w j (x i))
    (t : Summable fun i => orderNorm w j (x i)) :
    (∀ n, Summable (fun i => x i n)) ∧
    OrderSum w j (fun n => ∑' i, x i n) ∧
    orderNorm w j (fun n => ∑' i, x i n) ≤ ∑' i, orderNorm w j (x i) := by
  obtain ⟨d,h⟩ := absolute_columns p s t
  have b (n) := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (d n)) (pow_nonneg (p.nn n) j)
  have a := h.summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (p.nn n) _) (norm_nonneg _)) b
  exact ⟨fun n => (d n).of_norm,a,hasSum_le b a.hasSum h⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.absolute_columns
#print axioms MigrationGeometry.Carrier.LongPeriod.order_series
