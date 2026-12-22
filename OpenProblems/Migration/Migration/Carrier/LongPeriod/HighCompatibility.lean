import Migration.Carrier.LongPeriod.HighControl

/-! # Integral-to-continuous control and agreement for the assembled solution -/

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
variable {η L Q H : ℝ}
variable (D : Bases N η) [CompleteSpace E] {f : ℤ → E}

theorem high_trace (p : 0 < N) (u : 0 ≤ H)
    (v : ∀ i, Pair h g (D i) j L Q H) {f : ℤ → Data a b}
    (s : OrderSum (weight N) j f) :
    orderNorm (weight N) j (answer h g D (massScale a b) f) ≤
      H * 2^j * orderNorm (weight N) j f := by
  obtain ⟨l,e⟩ := slice_norm p η s
  have z := (order_finite_le (long_weight N).nn
    (fun i => ((v i).mass (l i)).continuous) (fun i => (v i).point (l i))).2
  rw [← Finset.mul_sum] at z
  rw [mul_assoc]
  exact z.trans (mul_le_mul_of_nonneg_left e u)

theorem high_common (p : 0 < N)
    (v : ∀ i, Pair h g (D i) j L Q H) {f : ℤ → Paths a b}
    (s : OrderSum (weight N) j f) :
    answer h g D (supScale a b) f =
      answer h g D (massScale a b) (incl a b ∘ f) ∧
    incl a b ∘ rateAnswer h g D (supScale a b) f =
      rateAnswer h g D (massScale a b) (incl a b ∘ f) := by
  have w (i) := (v i).common ((slice_norm p η s).1 i)
  constructor
  · exact Finset.sum_congr rfl (fun i _ => (w i).1)
  funext q
  simp only [rateAnswer,Function.comp_apply,Finset.sum_apply,map_sum]
  exact Finset.sum_congr rfl (fun i _ => congrFun (w i).2 q)

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.high_trace
#print axioms MigrationGeometry.Carrier.LongPeriod.high_common
