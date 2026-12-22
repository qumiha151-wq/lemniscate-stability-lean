import Migration.Carrier.CellFourier.JetColumns

/-! # Common lower-order operator supplied by the twenty-four columns -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (T : Times S)
  {p q : ℤ → Paths a b} {u v : ℤ → E} {C L : ℝ}
  {f g : ℝ → ℝ → ℂ}

open TwoModes Assembly
variable {η : ℝ} {y z : Macro.Slot → E}
  {Y : Macro.Slot → Paths a b} {U : ℤ → Paths a b}


variable {W : Column → ℤ → Paths a b} {M : Column → ℝ}
  {G : Column → ℝ → ℝ → ℂ}

def correction (N : ℤ) (W : Column → ℤ → Paths a b) : Law a b E :=
  fun y z U v => ∑ i, times T (W i) (entry N (S.out ∘ y) z (S.out ∘ U) v i)

def partCost (M : Column → ℝ) := (∑ i, M i) * allowance

theorem partCost_nn (b : ∀ i, 0 ≤ M i) : 0 ≤ partCost M :=
  mul_nonneg (Finset.sum_nonneg fun i _ => b i) allowance_pos.le

variable [CompleteSpace E] (n : 0 < N) (e : 0 < η) (l : η ≤ 1/2)
  (r : ∀ i, Expansion N j (W i) (G i) (M i))
include n e l r

theorem lower_estimate (t : Planar N S j η Y z C) (w : Vertical N S j U v L) :
    Bounded N j (correction T N W Y z U v) (extraCost (partCost M) η C L N) := by
  have b (i) := (r i).times_le T (entry_bound n t w e l i).1 (entry_bound n t w e l i).2
  obtain ⟨a,s⟩ := order_finite_le (long_weight N).nn (fun i => (b i).1) (fun i => (b i).2)
  refine ⟨a,s.trans_eq ?_⟩
  rw [← Finset.sum_mul,partCost,extraCost,extraCost,mul_assoc]

theorem lower : Lower N S (correction T N W) j η (partCost M) where
  size := fun t w => lower_estimate T n e l r t w
  linear := by
    intro y z U v C L y' z' U' v' C' L' t w t' w' d
    have h {I : Type} (f g : I → Paths a b) :
        S.out ∘ (d • f + g) = d • (S.out ∘ f) + S.out ∘ g := by
      funext i
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
    unfold correction
    rw [h,h,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [entry_linear,times_linear T (r i).sum
      (entry_bound n t w e l i).1 (entry_bound n t' w' e l i).1]

end

/-! ## The same family of coefficients works in both time norms -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (T : Times S)
  {p q : ℤ → Paths a b} {u v : ℤ → E} {C L : ℝ}
  {f g : ℝ → ℝ → ℂ}

open TwoModes Assembly
variable {η : ℝ} {y z : Macro.Slot → E}
  {Y : Macro.Slot → Paths a b} {U : ℤ → Paths a b}


variable {W : Column → ℤ → Paths a b} {M : Column → ℝ}
  {G : Column → ℝ → ℝ → ℂ}

theorem compatible (n : 0 < N) (e : 0 < η) (l : η ≤ 1/2)
    (r : ∀ i, Expansion N j (W i) (G i) (M i)) :
    Compatible N (correction (supTimes a b) N W) (correction (massTimes a b) N W)
      j η (partCost M) where
  sup := lower _ n e l r
  mass := lower _ n e l r
  map := by
    intro y z U v C L t w
    have h (i) := times_map (massTimes a b) (r i).sum (entry_bound n t w e l i).1
    funext m
    simp only [correction,Function.comp_apply,Finset.sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have b' := h i
    rw [entry_map] at b'
    exact congrFun b' m

theorem correction_value {Y Z : Macro.Slot → Paths a b} {U V : ℤ → Paths a b}
    {I : Column → ℝ → ℝ → ℂ} (n : 0 < N) (e : 0 < η) (l : η ≤ 1/2)
    (r : ∀ i, Expansion N j (W i) (G i) (M i))
    (t : Planar N (supScale a b) j η Y Z C) (w : Vertical N (supScale a b) j U V L)
    (a₁ : ∀ i, Represents N (entry N Y Z U V i) (I i)) :
    Represents N (correction (supTimes a b) N W Y Z U V) (fun t x => ∑ i, G i t x * I i t x) :=
  Represents.sum (F:=fun i t x => G i t x * I i t x) (fun i =>
    product_value (r i).sum (entry_bound n t w e l i).1 (r i).value (a₁ i))

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.lower
#print axioms MigrationGeometry.Carrier.CellFourier.compatible
#print axioms MigrationGeometry.Carrier.CellFourier.correction_value
