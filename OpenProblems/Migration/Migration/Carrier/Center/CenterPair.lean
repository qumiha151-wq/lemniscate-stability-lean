import Migration.Carrier.Center.CenterLinear

/-! # Simultaneous estimates for the two time norms on the central part -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {x : ℤ → ℤ → E}
variable [NormedSpace ℂ E]
variable [CompleteSpace E]
variable {A B d a b σ : ℝ} {c : ℝ × ℝ → ℝ} {S : Scale a b E}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
  {y : ℤ → ℤ → Paths a b} {z u : ℤ → ℤ → E}
variable (D : JacobiBasis 0) {L Q H C : ℝ}

def Bound (U : Scale a b E) (V : Times U) (N R : ℤ) (η : ℝ) (k j : ℕ) (L Q : ℝ) :=
  ∀ {x : ℤ → ℤ → E}, Mixed wt 0 wt j x →
    Approx h g V N j (down N R k (Frozen.project D x))
      (response h g D U N R k x) (velocity h g D U N R k x)
      (L * mixedNorm wt 0 wt j x) (η * Q * mixedNorm wt 0 wt j x)

structure Pair (N R : ℤ) (η : ℝ) (k j : ℕ) (L Q H : ℝ) : Prop where
  mass : Bound h g D (massScale a b) (massTimes a b) N R η k j L Q
  sup : Bound h g D (supScale a b) (supTimes a b) N R η k j L Q
  point : ∀ {x : ℤ → ℤ → Data a b}, Mixed wt 0 wt j x →
    orderNorm (weight N) j (response h g D (massScale a b) N R k x) ≤
      H * mixedNorm wt 0 wt j x
  common : ∀ {x : ℤ → ℤ → Paths a b}, Mixed wt 0 wt j x →
    response h g D (supScale a b) N R k x =
      response h g D (massScale a b) N R k (fun n => incl a b ∘ x n) ∧
    incl a b ∘ velocity h g D (supScale a b) N R k x =
      velocity h g D (massScale a b) N R k (fun n => incl a b ∘ x n)
  linear₁ : Linear h g D (massScale a b) N R k j
  linear₂ : Linear h g D (supScale a b) N R k j

theorem paired (s : Scales N R η) (d : j+4 ≤ k)
    (q : orderNorm wt k (h.multiplier g) ≤ C) (v : Frozen.Joint D h g 0 j L H) :
    Pair h g D N R η k j L (price k j C * L) H where
  mass t := response_estimate h g _ D s d t q (v.integral t).1
  sup t := response_estimate h g _ D s d t q (v.uniform t)
  point t := ((down_bound s (show j ≤ k by omega) (v.integral t).2.1).2).trans
    (v.integral t).2.2
  common t := response_common h g D s k t
  linear₁ := response_linear h g D s _ _ _
  linear₂ := response_linear h g D s _ _ _

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.paired
