import Migration.Carrier.LongPeriod.OperatorAssembly

/-! # Sum approximate inverses and their errors by the triangle inequality -/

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

theorem approx_finite (p : 0 < N) {Y : I → ℤ → Paths a b} {Z : I → ℤ → E}
    {L Q : I → ℝ} (s : ∀ i, Approx h g T N j (f i) (Y i) (Z i) (L i) (Q i)) :
    Approx h g T N j (∑ i, f i) (∑ i, Y i) (∑ i, Z i) (∑ i, L i) (∑ i, Q i) := by
  have d : S.out ∘ (∑ i, Y i) = ∑ i, S.out ∘ Y i := by
    funext q
    simp only [Function.comp_apply,Finset.sum_apply,map_sum]
  have e : lhs h g T N (∑ i, Y i) (∑ i, Z i) - (∑ i, f i) =
      ∑ i, (lhs h g T N (Y i) (Z i) - f i) := by
    rw [lhs_finite h g T p (fun i => (s i).spatial),Finset.sum_sub_distrib]
  have l := (long_weight N).nn
  obtain ⟨a,u⟩ := order_finite l (fun i => (s i).temporal)
  obtain ⟨b,v⟩ := order_finite l (fun i => (s i).spatial)
  obtain ⟨c,w⟩ := order_finite_le l (fun i => (s i).residual) (fun i => (s i).small)
  refine ⟨?_,(order_finite l (fun i => (s i).continuous)).1,a,d.symm ▸ b,?_,e.symm ▸ c,?_⟩
  · intro q
    rw [Finset.sum_apply,Finset.sum_apply,map_sum]
    exact evolves_sum (fun i => (s i).time q) (hasSum_fintype _) (hasSum_fintype _)
  · rw [d]
    apply (add_le_add u v).trans
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (s i).bound
  rw [e]
  exact w

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.approx_finite
