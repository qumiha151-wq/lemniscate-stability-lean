import Migration.Carrier.LongPeriod.LineLinear

/-! # A change of variables for a slow multiplier along the physical line -/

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

def shift (N r q : ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun t := (slow N r q t.1 - t.2, t.1)
  invFun t := (t.2, slow N r q t.2 - t.1)
  left_inv := by rintro ⟨l,m⟩; simp
  right_inv := by rintro ⟨l,m⟩; simp

theorem slow_sub (N r q l m : ℤ) :
    slow N r q l - m = slow N r (q-m) l := by
  unfold slow
  ring

theorem shifted_sum (N r q : ℤ) (s : Mixed wt k wt j x) :
    Summable (fun t : ℤ × ℤ => ‖x (slow N r q t.1-t.2) t.1‖) :=
  (shift N r q).summable_iff.mpr (s.absolute wt_one wt_one)

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.shift
#print axioms MigrationGeometry.Carrier.LongPeriod.shifted_sum
