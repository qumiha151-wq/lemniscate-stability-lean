import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An abstract forcing-space correction for a bounded first-order
perturbation after inversion. No particular operator domain or spectral
property is assumed beyond the stated inverse and norm bounds. -/

noncomputable section
universe u
namespace LengthGrowth.RotatingFront.Drift

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Pointwise absorption gives the norm bound without any nontriviality
assumption on the forcing space or a norm-one identity hypothesis. -/
theorem correction_bound (K U : H →L[𝕜] H) (hK : ‖K‖ ≤ 61/80)
    (he : (1 + K) * U = 1) : ‖U‖ ≤ 80/19 := by
  apply U.opNorm_le_bound (by norm_num)
  intro x
  have e : U x + K (U x) = x := DFunLike.congr_fun he x
  have hu : ‖U x‖ ≤ ‖x‖ + ‖K (U x)‖ := by
    calc
      _ = ‖x - K (U x)‖ := by rw [← eq_sub_iff_add_eq.mpr e]
      _ ≤ _ := norm_sub_le _ _
  have hk := (K.le_opNorm (U x)).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  linarith only [hu,hk]

/-- The Neumann inverse acts entirely in the forcing space. -/
theorem forcing_inverse [CompleteSpace H] (K : H →L[𝕜] H) (hK : ‖K‖ ≤ 61/80) :
    ∃ U : H →L[𝕜] H, (1+K)*U = 1 ∧ U*(1+K) = 1 ∧ ‖U‖ ≤ 80/19 := by
  have h : ‖-K‖ < 1 := by rw [norm_neg]; linarith only [hK]
  let u := Units.oneSub (-K) h
  have v : (u : H →L[𝕜] H) = 1 + K := by
    unfold u
    rw [Units.val_oneSub, sub_neg_eq_add]
  have e := u.mul_inv
  have e' := u.inv_mul
  rw [v] at e e'
  exact ⟨↑u⁻¹, e, e', correction_bound K _ hK e⟩

theorem drift_bound (D : E →L[𝕜] H) (R : H →L[𝕜] E)
    (hD : ‖D.comp R‖ ≤ 61/10) (w : 𝕜) (hw : ‖w‖ ≤ 1/8) :
    ‖w • (D.comp R)‖ ≤ 61/80 := by
  rw [norm_smul]
  exact (mul_le_mul hw hD (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- Any right inverse of the perturbed map obeys the bound for a test
operator if the original inverse acts on the left. -/
theorem test_bound {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (A D : E →L[𝕜] H) (R S : H →L[𝕜] E) (hRA : R.comp A = ContinuousLinearMap.id 𝕜 E)
    (hD : ‖D.comp R‖ ≤ 61/10) (w : 𝕜) (hw : ‖w‖ ≤ 1/8)
    (hS : (A + w • D).comp S = ContinuousLinearMap.id 𝕜 H)
    (T : E →L[𝕜] Z) : ‖T.comp S‖ ≤ (80/19)*‖T.comp R‖ := by
  have ra (x : E) : R (A x) = x := DFunLike.congr_fun hRA x
  have eqn : (1 + w • (D.comp R)) * (A.comp S) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    change A (S x) + w • D (R (A (S x))) = x
    rw [ra]
    exact DFunLike.congr_fun hS x
  have normU := correction_bound _ _ (drift_bound D R hD w hw) eqn
  have fact : T.comp S = (T.comp R).comp (A.comp S) := by
    apply ContinuousLinearMap.ext
    intro x
    change T (S x) = T (R (A (S x)))
    rw [ra]
  rw [fact, mul_comm]
  exact ((T.comp R).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left normU (norm_nonneg _))

/-- The same inverse works for every observation of the solution. Only
the forcing space must be complete. The scalar may in particular be complex. -/
theorem corrected_inverse [CompleteSpace H]
    (A D : E →L[𝕜] H) (R : H →L[𝕜] E)
    (hAR : A.comp R = ContinuousLinearMap.id 𝕜 H)
    (hRA : R.comp A = ContinuousLinearMap.id 𝕜 E)
    (hD : ‖D.comp R‖ ≤ 61/10) (w : 𝕜) (hw : ‖w‖ ≤ 1/8) :
    ∃ S : H →L[𝕜] E,
      (A + w • D).comp S = ContinuousLinearMap.id 𝕜 H ∧
      S.comp (A + w • D) = ContinuousLinearMap.id 𝕜 E ∧
      ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (T : E →L[𝕜] Z),
        ‖T.comp S‖ ≤ (80/19)*‖T.comp R‖ := by
  obtain ⟨U,hu,hu',bound⟩ := forcing_inverse _ (drift_bound D R hD w hw)
  have ar (x : H) : A (R x) = x := DFunLike.congr_fun hAR x
  have ra (x : E) : R (A x) = x := DFunLike.congr_fun hRA x
  refine ⟨R.comp U, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change A (R (U x)) + w • D (R (U x)) = x
    rw [ar]
    exact DFunLike.congr_fun hu x
  · apply ContinuousLinearMap.ext
    intro x
    have eqn : U (A x + w • D (R (A x))) = A x := DFunLike.congr_fun hu' (A x)
    rw [ra] at eqn
    change R (U (A x + w • D x)) = x
    rw [eqn,ra]
  · intro Z _ _ T
    rw [← ContinuousLinearMap.comp_assoc, mul_comm]
    exact ((T.comp R).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left bound (norm_nonneg _))

theorem corrected_inverse_sub [CompleteSpace H]
    (A D : E →L[𝕜] H) (R : H →L[𝕜] E)
    (hAR : A.comp R = ContinuousLinearMap.id 𝕜 H)
    (hRA : R.comp A = ContinuousLinearMap.id 𝕜 E)
    (hD : ‖D.comp R‖ ≤ 61/10) (w : 𝕜) (hw : ‖w‖ ≤ 1/8) :
    ∃ S : H →L[𝕜] E,
      (A - w • D).comp S = ContinuousLinearMap.id 𝕜 H ∧
      S.comp (A - w • D) = ContinuousLinearMap.id 𝕜 E ∧
      ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (T : E →L[𝕜] Z),
        ‖T.comp S‖ ≤ (80/19)*‖T.comp R‖ := by
  simpa only [neg_smul, sub_eq_add_neg] using
    corrected_inverse A D R hAR hRA hD (-w) (by rwa [norm_neg])

end LengthGrowth.RotatingFront.Drift

#print axioms LengthGrowth.RotatingFront.Drift.forcing_inverse
#print axioms LengthGrowth.RotatingFront.Drift.test_bound
#print axioms LengthGrowth.RotatingFront.Drift.corrected_inverse
#print axioms LengthGrowth.RotatingFront.Drift.corrected_inverse_sub
