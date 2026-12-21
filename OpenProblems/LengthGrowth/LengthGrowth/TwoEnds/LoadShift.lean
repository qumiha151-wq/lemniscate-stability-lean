import LengthGrowth.TwoEnds.TruncatedLaw

/-! # Small linear changes of load preserve the paired domain and the continuous-trace estimate -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Cut
variable {M : ArmModel a}

variable {C : ℝ} {D E₀ : Loads → PairFields → Prop}

def Shifts (D E : Loads → PairFields → Prop) (T : PairFields →L[ℝ] Loads) : Prop :=
  ∀ g Y, D g Y → E (g - T Y) Y

theorem MovingInverse.shift (R : MovingInverse l m w η C D) (hc : 0 ≤ C)
    (T : PairFields →L[ℝ] Loads) (k : Shifts D E₀ T) (b : ‖T‖ * C ≤ 1/2) :
    Nonempty (MovingInverse l m w η (C*2) E₀) := by
  have p : ‖-(T.comp R.S)‖ ≤ 1/2 := by
    rw [norm_neg]
    exact (T.opNorm_comp_le R.S).trans
      ((mul_le_mul_of_nonneg_left (R.norm hc) (norm_nonneg _)).trans b)
  obtain ⟨U,u,e⟩ := invert_half _ p
  refine ⟨R.S.comp U,fun g => R.regular (U g),fun g => ?_,fun g => ?_⟩
  · apply (R.bound (U g)).enlarge
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (U.le_of_opNorm_le u g) hc
  · have he : U g - T (R.S (U g)) = g := by
      rw [sub_eq_add_neg]
      exact e g
    have h := k _ _ (R.equation (U g))
    rw [he] at h
    exact h

theorem two_load_bound {T U : Fields →L[ℝ] Forcing} (hc : 0 ≤ C)
    (b : ‖T‖ ≤ C) (d : ‖U‖ ≤ C) : ‖T.prodMap U‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro Y
  rw [Prod.norm_def]
  exact max_le ((T.le_of_opNorm_le b Y.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le Y) hc))
    ((U.le_of_opNorm_le d Y.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le Y) hc))

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.MovingInverse.shift
#print axioms LengthGrowth.TwoEnds.two_load_bound
