import Migration.Carrier.LongPeriod.ResidueLinear

/-! # Both time norms on a single noncentral physical residue class -/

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
variable (D : JacobiBasis (waveNo N r))
  [CompleteSpace E] {f : ℤ → E} {C L H : ℝ}

def Bound (R : Scale a b E) (U : Times R) (j : ℕ) (L Q : ℝ) :=
  ∀ {f : ℤ → E}, OrderSum wt j f →
    Approx h g U N j (coset N r f) (field h g D R f) (speed h g D R f)
      (L * orderNorm wt j f) ((N:ℝ)⁻¹ * Q * orderNorm wt j f)

structure Pair (j : ℕ) (L Q H : ℝ) : Prop where
  mass : Bound h g D (massScale a b) (massTimes a b) j L Q
  sup : Bound h g D (supScale a b) (supTimes a b) j L Q
  point : ∀ {f : ℤ → Data a b}, OrderSum wt j f →
    orderNorm (weight N) j (field h g D (massScale a b) f) ≤ H * orderNorm wt j f
  common : ∀ {f : ℤ → Paths a b}, OrderSum wt j f →
    field h g D (supScale a b) f = field h g D (massScale a b) (incl a b ∘ f) ∧
    incl a b ∘ speed h g D (supScale a b) f = speed h g D (massScale a b) (incl a b ∘ f)
  linear₁ : Linear h g D (massScale a b) j
  linear₂ : Linear h g D (supScale a b) j

theorem paired (p : 0 < N) (u : |waveNo N r| ≤ 1)
    (o : 0 < ‖Frequency.phase (waveNo N r) - 1‖) (b : orderNorm wt j (h.multiplier g) ≤ C)
    (v : Frozen.Joint D h g (j+4) j L H) :
    Pair h g D j (2^(j+4) * L) (factor j C * L) (2^j * H) where
  mass s := residue h g _ D p u o b s (v.integral (lift_bound s _).1).1
  sup s := residue h g _ D p u o b s (v.uniform (lift_bound s _).1)
  point s := trace h g D p u s v
  common s := agreement h g D s v
  linear₁ := residue_linear h g D _ u _
  linear₂ := residue_linear h g D _ u _

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.paired
