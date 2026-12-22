import Migration.Carrier.LongPeriod.HighLinear

/-! # The two time estimates and the common solution on all noncentral input modes -/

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

def HighBound (R : Scale a b E) (U : Times R) (j : ℕ) (L Q : ℝ) :=
  ∀ {f : ℤ → E}, OrderSum (weight N) j f →
    Approx h g U N j (high N η f) (answer h g D R f) (rateAnswer h g D R f)
      (L * orderNorm (weight N) j f) ((N:ℝ)⁻¹ * Q * orderNorm (weight N) j f)

structure HighPair (j : ℕ) (L Q H : ℝ) : Prop where
  mass : HighBound h g D (massScale a b) (massTimes a b) j L Q
  sup : HighBound h g D (supScale a b) (supTimes a b) j L Q
  point : ∀ {f : ℤ → Data a b}, OrderSum (weight N) j f →
    orderNorm (weight N) j (answer h g D (massScale a b) f) ≤ H * orderNorm (weight N) j f
  common : ∀ {f : ℤ → Paths a b}, OrderSum (weight N) j f →
    answer h g D (supScale a b) f = answer h g D (massScale a b) (incl a b ∘ f) ∧
    incl a b ∘ rateAnswer h g D (supScale a b) f =
      rateAnswer h g D (massScale a b) (incl a b ∘ f)
  linear₁ : HighLinear h g D (massScale a b) j
  linear₂ : HighLinear h g D (supScale a b) j

theorem high_pair (p : 0 < N) (l : 0 ≤ L) (m : 0 ≤ Q) (u : 0 ≤ H)
    (v : ∀ i, Pair h g (D i) j L Q H) :
    HighPair h g D j (L * 2^j) (Q * 2^j) (H * 2^j) where
  mass s := high_control h g _ D p l m (fun i => (v i).mass) s
  sup s := high_control h g _ D p l m (fun i => (v i).sup) s
  point s := high_trace h g D p u v s
  common s := high_common h g D p v s
  linear₁ := high_linear h g D _ p _
  linear₂ := high_linear h g D _ p _

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.high_pair
