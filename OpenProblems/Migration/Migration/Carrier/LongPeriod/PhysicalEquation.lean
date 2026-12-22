import Migration.Carrier.LongPeriod.RateResidual

/-! # The remaining right-hand side is exactly the phase difference multiplied by the rate -/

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

def lhs (N : ℤ) (Y : ℤ → Paths a b) (Z : ℤ → E) :=
  Z + times h g T (physical N (S.out ∘ Y))

def defect (N r : ℤ) (y : ℤ → ℤ → Paths a b) :=
  times h g T (fold N r (error N r (Frozen.pathValue S y)))

theorem defect_product (p : 0 < N) (u : |waveNo N r| ≤ 1)
    (v : Mixed wt (j+4) wt (j+4) (Frozen.pathValue S y)) (q : ℤ) :
    HasSum (fun i => T.op (h.multiplier g i)
      (fold N r (error N r (Frozen.pathValue S y)) (q-i))) (defect h g T N r y q) :=
  (times_bound h g T p
    (physical_error p u (lower_fast v (show j+3 ≤ j+4 by omega)).1).1).1 q

theorem physical_product (p : 0 < N) (u : |waveNo N r| ≤ 1)
    (e : Frozen.Equation h g T (waveNo N r) f y z)
    (s : Mixed wt (j+4) wt j f) (t : Mixed wt (j+4) wt j z)
    (w : Mixed wt (j+4) wt j y) (v : Mixed wt (j+4) wt (j+4) (Frozen.pathValue S y))
    (q : ℤ) :
    HasSum (fun i => T.op (h.multiplier g i)
      (physical N (S.out ∘ fold N r y) (q-i)))
      (fold N r f q - fold N r z q + defect h g T N r y q) := by
  have b := physical_difference p r v (jacobi_mixed u v)
  rw [sub_eq_iff_eq_add] at b
  apply ((cell_product h g T N r u e s t v q).add
    (defect_product h g T p u v q)).congr_fun
  intro i
  rw [line_value N r S w,b,Pi.add_apply,map_add,add_comm]

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.defect_product
#print axioms MigrationGeometry.Carrier.LongPeriod.physical_product
