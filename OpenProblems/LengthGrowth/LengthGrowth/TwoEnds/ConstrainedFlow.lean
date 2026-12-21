import LengthGrowth.TwoEnds.ScaleConstrained

/-! # Exact initial constraint, signed central traces and strong bounds on the moving arms -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {K : ArmModel a}

variable {P Q : Loads → PairFields → Prop}

def LinearResult (a : Profile) (n : ℤ) (l m η : ℝ) (g : Loads) (h : Targets)
    (Y : PairFields) (A : ℝ) : Prop :=
  Solves a l m η g Y ∧ PairBound Y A ∧
    ∃ u v, Follows Y.1 u ∧ Follows Y.2 v ∧
      fderiv ℝ (constraints a n m l) 0 (u 0 0,v 0 0) = h ∧
      (∀ t, 0 ≤ t → MatchLow (u t) (v t)) ∧ ∀ t, ‖(u t,v t)‖ ≤ A

theorem Constrained.result (U : Constrained a n l m η C (TruncatedLaw a l m))
    {g : Loads} (d : RealPair g) (h : Targets) {A : ℝ}
    (b : PairBound (U.S (g,h)) A) : LinearResult a n l m η g h (U.S (g,h)) A := by
  obtain ⟨u,v,p,q,k,j⟩ := b.paths (U.regular _).center
  exact ⟨U.solves d h,b,u,v,p,q,U.target g h u v p q,k,j⟩

theorem Constrained.joint_norm (U : Constrained a n l m η C P) (hl : 1 ≤ l) (c : 0 ≤ C) :
    ‖U.S‖ ≤ C*2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  rintro ⟨g,h⟩
  refine (U.bound g h).norm.trans ?_
  rw [mul_assoc,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (norm_fst_le (g,h))
    ((div_le_self (norm_nonneg h) (Real.one_le_sqrt.mpr hl)).trans (norm_snd_le (g,h)))) c

def AtLength (a : Profile) (n : ℤ) (R η C : ℝ) : Prop :=
  ∃ S : JointInput →L[ℝ] PairFields, ‖S‖ ≤ C ∧
    ∀ g, RealPair g → ∀ h,
      LinearResult a n (plusEnd n R) (minusEnd n R) η g h (S (g,h))
        (C * (‖g‖ + ‖h‖ / sqrt R)) ∧
      PairBound (S (g,h)) (C * (sqrt R * ‖g‖ + ‖h‖))

theorem at_length (U : Constrained a n (plusEnd n R) (minusEnd n R) η C
    (TruncatedLaw a (plusEnd n R) (minusEnd n R))) (c : 0 ≤ C)
    (e : |(n:ℝ)*π| ≤ R) (r : 2 ≤ R) : AtLength a n R η (C*2) := by
  have p := (reference_ends e).2.1.1
  have q : 1 ≤ R := by linarith
  refine ⟨U.S,U.joint_norm (by linarith) c,fun g d h => ?_⟩
  have b := U.scaled q p c g h
  exact ⟨U.result d h b,b.enlarge (mul_le_mul_of_nonneg_left (scale_weaker q g h)
    (by positivity))⟩

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.Constrained.result
#print axioms LengthGrowth.TwoEnds.Closing.Constrained.joint_norm
#print axioms LengthGrowth.TwoEnds.Closing.at_length
