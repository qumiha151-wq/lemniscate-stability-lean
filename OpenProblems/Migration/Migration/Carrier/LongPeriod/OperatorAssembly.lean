import Migration.Carrier.LongPeriod.PhysicalBound

/-! # Physical differentiation and multiplication commute with class assembly -/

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
variable [CompleteSpace E] {I : Type*} [Fintype I] {f : I → ℤ → E}

theorem physical_finite (p : 0 < N) (s : ∀ i, OrderSum (weight N) (j+4) (f i)) :
    physical N (∑ i, f i) = ∑ i, physical N (f i) := by
  funext q
  rw [Finset.sum_apply]
  apply HasSum.tsum_eq
  apply (hasSum_sum (fun i _ => (physical_bound p (s i)).1 q)).congr_fun
  intro t
  rw [Finset.sum_apply,Finset.smul_sum]

theorem times_finite (p : 0 < N) (s : ∀ i, OrderSum (weight N) j (f i)) :
    times h g T (∑ i, f i) = ∑ i, times h g T (f i) := by
  funext q
  rw [Finset.sum_apply]
  apply HasSum.tsum_eq
  apply (hasSum_sum (fun i _ => (times_bound h g T p (s i)).1 q)).congr_fun
  intro t
  simp only [Finset.sum_apply,map_sum]

theorem lhs_finite (p : 0 < N) {Y : I → ℤ → Paths a b} {Z : I → ℤ → E}
    (s : ∀ i, OrderSum (weight N) (j+4) (S.out ∘ Y i)) :
    lhs h g T N (∑ i, Y i) (∑ i, Z i) = ∑ i, lhs h g T N (Y i) (Z i) := by
  have d : S.out ∘ (∑ i, Y i) = ∑ i, S.out ∘ Y i := by
    funext q
    simp only [Function.comp_apply,Finset.sum_apply,map_sum]
  unfold lhs
  rw [d,physical_finite p s,times_finite h g T p
    (fun i => (physical_bound p (s i)).2.1),Finset.sum_add_distrib]

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.lhs_finite
#print axioms MigrationGeometry.Carrier.LongPeriod.physical_finite
#print axioms MigrationGeometry.Carrier.LongPeriod.times_finite
