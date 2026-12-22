import Migration.Carrier.Evolution.Channel

/-! # Move the time norm through the two series for the response -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x : ℤ → E} {δ : ℝ}
namespace Rate
variable (h : Rate c A B d) (g : Clock A B a b σ) (S : Scale a b E)

theorem value_series (ν : ℝ) (s : OrderSum wt k x) (n : ℤ) :
    HasSum (fun i => S.out (h.entry g ν (n-i) (S.into (x i)))) (h.value g S ν x n) :=
  S.out.hasSum ((h.responses g ν (S.input s)).1 n)

theorem drag_series (ν : ℝ) (s : OrderSum wt k x) (n : ℤ) :
    HasSum (fun i => (ν:ℂ) • S.out (h.productEntry g ν (n-i) (S.into (x i))))
      (h.drag g S ν x n) :=
  (S.out.hasSum ((h.responses g ν (S.input s)).2.1 n)).const_smul _

theorem value_eq (ν : ℝ) (s : OrderSum wt k x) :
    h.value g S ν x =
      combine (fun n z => S.out (h.entry g ν n (S.into z))) x :=
  funext fun n => (h.value_series g S ν s n).tsum_eq.symm

theorem drag_eq (ν : ℝ) (s : OrderSum wt k x) :
    h.drag g S ν x =
      combine (fun n z => (ν:ℂ) • S.out (h.productEntry g ν n (S.into z))) x :=
  funext fun n => (h.drag_series g S ν s n).tsum_eq.symm

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.value_eq
#print axioms MigrationGeometry.Carrier.Evolution.Rate.drag_eq
