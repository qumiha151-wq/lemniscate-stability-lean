import Migration.Carrier.LongPeriod.CellRowSum

/-! # Injectivity of the double sum for the Jacobi operator after restriction -/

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

def fastIndex (N r q : ℤ) (a : ℤ × ℤ) : ℤ × ℤ := (slow N r q a.1, a.1 - a.2)

theorem fast_injective (p : 0 < N) (r q : ℤ) : Function.Injective (fastIndex N r q) := by
  rintro ⟨l,t⟩ ⟨i,u⟩ e
  simp only [fastIndex,slow,Prod.mk.injEq,sub_right_inj,mul_right_inj' p.ne'] at e
  obtain ⟨rfl,w⟩ := e
  exact Prod.ext rfl (sub_right_inj.mp w)

theorem slow_step (N r q l t : ℤ) :
    slow N r (q-N*t) (l-t) = slow N r q l := by
  unfold slow
  ring

theorem fast_sum (p : 0 < N) (r q : ℤ) (s : Mixed wt k wt j x) :
    Summable (fun a : ℤ × ℤ => ‖x (slow N r q a.1) (a.1-a.2)‖) :=
  (s.absolute wt_one wt_one).comp_injective (fast_injective p r q)

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.fast_sum
#print axioms MigrationGeometry.Carrier.LongPeriod.fast_injective
