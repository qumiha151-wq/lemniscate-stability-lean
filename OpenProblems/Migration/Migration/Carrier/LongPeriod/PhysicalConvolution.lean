import Migration.Carrier.LongPeriod.PhysicalWeight

/-! # An absolutely summable multiplier between Banach-valued coefficient spaces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {w B : ℤ → ℝ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [CompleteSpace F] {f : ℤ → E}

def conv (T : ℤ → E → F) (f : ℤ → E) (q : ℤ) := ∑' i, T i (f (q-i))

theorem Weight.conv (u : Weight w) (b : ∀ i, 0 ≤ B i)
    (s : Summable (fun i => w i ^ j * B i)) {T : ℤ → E → F}
    (g : ∀ i x, ‖T i x‖ ≤ B i * ‖x‖) (t : OrderSum w j f) :
    (∀ q, HasSum (fun i => T i (f (q-i))) (conv T f q)) ∧
    OrderSum w j (conv T f) ∧
    orderNorm w j (conv T f) ≤ (∑' i, w i ^ j * B i) * orderNorm w j f := by
  obtain ⟨a,v,h⟩ := (u.transfer b s).apply (fun _ => norm_nonneg _) t
    (fun i q => T (q-i) (f i)) (fun _ _ => g _ _)
  have e (q) : HasSum (fun i => T i (f (q-i))) (∑' i, T (q-i) (f i)) := by
    apply ((Equiv.subLeft q).hasSum_iff.mpr (a q).hasSum).congr_fun
    intro i
    simp only [Function.comp_apply,Equiv.subLeft_apply,sub_sub_cancel]
  have d : LongPeriod.conv T f = (fun q => ∑' i, T (q-i) (f i)) :=
    funext fun q => (e q).tsum_eq
  rw [d]
  exact ⟨e,v,h⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.Weight.conv
