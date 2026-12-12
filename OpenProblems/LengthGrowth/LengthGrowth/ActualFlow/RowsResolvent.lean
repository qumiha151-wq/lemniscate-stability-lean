import LengthGrowth.ActualFlow.RowsDomain
import LengthGrowth.ActualFlow.ShortDrift

noncomputable section
namespace LengthGrowth.RotatingFront.Rows

/-- The constant-coefficient operator on the half-line domain, including drift. -/
def farL (w : ℝ) : D →L[ℂ] H :=
  -(coordL 4) - (5/2:ℂ) • coordL 2 - (2:ℂ) • coordL 0 - (w:ℂ) • coordL 1

def pencil (A : D →L[ℂ] H) (z : ℂ) : D →L[ℂ] H := z • coordL 0 - A

theorem pencil_drift (w : ℝ) (z : ℂ) :
    pencil (farL w) z = pencil (farL 0) z + (w:ℂ) • coordL 1 := by
  apply ContinuousLinearMap.ext
  intro x
  let B := (-(coordL 4) - (5/2:ℂ) • coordL 2 - (2:ℂ) • coordL 0) x
  change z • coordL 0 x - (B - (w:ℂ) • coordL 1 x) =
    z • coordL 0 x - (B - ((0:ℝ):ℂ) • coordL 1 x) + (w:ℂ) • coordL 1 x
  rw [Complex.ofReal_zero,zero_smul]
  abel

/-- Correct the zero-drift inverse in the forcing space. The bound holds
simultaneously for all bounded observations of the recovered jet. -/
theorem far_inverse {w : ℝ} {z : ℂ} (R : H →L[ℂ] D)
    (hAR : (pencil (farL 0) z).comp R = ContinuousLinearMap.id ℂ H)
    (hRA : R.comp (pencil (farL 0) z) = ContinuousLinearMap.id ℂ D)
    (hD : ‖(coordL 1).comp R‖ ≤ 61/10) (hw : |w| ≤ 1/8) :
    ∃ S : H →L[ℂ] D,
      (pencil (farL w) z).comp S = ContinuousLinearMap.id ℂ H ∧
      S.comp (pencil (farL w) z) = ContinuousLinearMap.id ℂ D ∧
      ∀ T : D →L[ℂ] H, ‖T.comp S‖ ≤ (80/19)*‖T.comp R‖ := by
  have h : ‖(w:ℂ)‖ ≤ 1/8 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨S,hS,hS',ht⟩ := Drift.corrected_inverse (pencil (farL 0) z) (coordL 1)
    R hAR hRA hD (w:ℂ) h
  rw [pencil_drift w z]
  exact ⟨S,hS,hS',fun T => ht H T⟩

/-- With a half-size error, the inverse of the correction has norm at most two. -/
private theorem half_inverse (B : H →L[ℂ] H) (hB : ‖B‖ ≤ 1/2) :
    ∃ U : H →L[ℂ] H, (1-B)*U = 1 ∧ U*(1-B) = 1 ∧ ‖U‖ ≤ 2 := by
  obtain ⟨U,hu,hu',_⟩ := Drift.forcing_inverse (-B)
    (by rw [norm_neg]; linarith only [hB])
  rw [← sub_eq_add_neg] at hu hu'
  refine ⟨U,hu,hu',?_⟩
  apply U.opNorm_le_bound (by norm_num)
  intro x
  have e : U x - B (U x) = x := DFunLike.congr_fun hu x
  have h : ‖U x‖ ≤ ‖x‖ + ‖B (U x)‖ := by
    calc
      _ = ‖x + B (U x)‖ := congrArg norm (sub_eq_iff_eq_add.mp e)
      _ ≤ _ := norm_add_le _ _
  have k := (B.le_opNorm (U x)).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  linarith only [h,k]

/-- A further perturbation of the drifted operator is allowed to be as large
as one half after composition with its inverse. -/
theorem perturbed_inverse {w : ℝ} {z : ℂ} (S : H →L[ℂ] D) (K : D →L[ℂ] H)
    (hAS : (pencil (farL w) z).comp S = ContinuousLinearMap.id ℂ H)
    (hSA : S.comp (pencil (farL w) z) = ContinuousLinearMap.id ℂ D)
    (hK : ‖K.comp S‖ ≤ 1/2) :
    ∃ R : H →L[ℂ] D,
      (pencil (farL w + K) z).comp R = ContinuousLinearMap.id ℂ H ∧
      R.comp (pencil (farL w + K) z) = ContinuousLinearMap.id ℂ D ∧
      ∀ T : D →L[ℂ] H, ‖T.comp R‖ ≤ 2*‖T.comp S‖ := by
  obtain ⟨U,hu,hu',hU⟩ := half_inverse (K.comp S) hK
  let A := pencil (farL w) z
  have eq : pencil (farL w + K) z = A - K := by
    apply ContinuousLinearMap.ext
    intro x
    change z • coordL 0 x - (farL w x + K x) = z • coordL 0 x - farL w x - K x
    abel
  have right (x : H) : A (S x) = x := DFunLike.congr_fun hAS x
  have left (x : D) : S (A x) = x := DFunLike.congr_fun hSA x
  rw [eq]
  refine ⟨S.comp U,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change A (S (U x)) - K (S (U x)) = x
    rw [right]
    exact DFunLike.congr_fun hu x
  · apply ContinuousLinearMap.ext
    intro x
    have he : U (A x - K (S (A x))) = A x := DFunLike.congr_fun hu' (A x)
    rw [left] at he
    change S (U (A x - K x)) = x
    rw [he,left]
  · intro T
    rw [← ContinuousLinearMap.comp_assoc,mul_comm]
    exact ((T.comp S).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left hU (norm_nonneg _))

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.far_inverse
#print axioms LengthGrowth.RotatingFront.Rows.perturbed_inverse
