import Migration.Carrier.LongPeriod.LowerOrders

/-! # Lift a single residue class to the zero slow frequency at every order -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
  {E : Type*} [NormedAddCommGroup E] {x : ℤ → ℤ → E}
variable {f : ℤ → E}

def lift (f : ℤ → E) (m : ℤ) := if m = 0 then f else 0

theorem lift_bound (s : OrderSum wt j f) (k : ℕ) :
    Mixed wt k wt j (lift f) ∧ mixedNorm wt k wt j (lift f) = orderNorm wt j f := by
  have u (m) : OrderSum wt j (lift f m) := by
    unfold lift
    split
    · exact s
    exact (order_zero ..).1
  have w : HasSum (fun m => wt m ^ k * orderNorm wt j (lift f m)) (orderNorm wt j f) := by
    apply (hasSum_ite_eq (0 : ℤ) (orderNorm wt j f)).congr_fun
    intro m
    by_cases h : m = 0
    · simp [h,lift,wt]
    rw [lift,if_neg h,(order_zero ..).2,mul_zero,if_neg h]
  exact ⟨⟨u,w.summable⟩,w.tsum_eq⟩

def coset (N r : ℤ) (f : ℤ → E) := fold N r (lift f)

theorem coset_at (p : 0 < N) (r : ℤ) (f : ℤ → E) (l : ℤ) :
    coset N r f (r + N*l) = f l := by
  apply HasSum.tsum_eq
  apply (hasSum_ite_eq l (f l)).congr_fun
  intro i
  have h : slow N r (r+N*l) i = 0 ↔ i = l := by
    rw [slow,add_sub_cancel_left,sub_eq_zero,mul_right_inj' p.ne',eq_comm]
  by_cases w : i = l
  · rw [lift,if_pos (h.mpr w),if_pos w,w]
  simp only [lift,if_neg (mt h.mp w),Pi.zero_apply,if_neg w]

theorem coset_out {N r q : ℤ} (u : ¬ N ∣ q-r) (f : ℤ → E) : coset N r f q = 0 := by
  apply HasSum.tsum_eq
  apply hasSum_zero.congr_fun
  intro i
  have w : slow N r q i ≠ 0 := fun t => u ⟨i,sub_eq_zero.mp t⟩
  simp only [lift,if_neg w,Pi.zero_apply]

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.lift_bound
#print axioms MigrationGeometry.Carrier.LongPeriod.coset_at
#print axioms MigrationGeometry.Carrier.LongPeriod.coset_out
