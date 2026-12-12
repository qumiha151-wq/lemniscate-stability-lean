import LengthGrowth.ActualFlow.ShortNonlinear
import LengthGrowth.ActualFlow.ShortPolynomialRows
import LengthGrowth.ActualFlow.ShortScaled
noncomputable section
open Real Set Polynomial
namespace LengthGrowth.RotatingFront.Short.Packed
open Matching Tail Signed

abbrev VectorP := Fin 5 → ℤ[X]
abbrev FrameP := Fin 2 → VectorP

def sample (y : VectorP) (x : ℝ) : State := fun j => Signed.scale (y j) x
def column (i : Fin 2) : State →L[ℝ] Frame := ContinuousLinearMap.smulRightL ℝ _ _ (at2 i)
def response (w : FrameP) (x : ℝ) : Frame :=
  column 0 (sample (w 0) x) + column 1 (sample (w 1) x)

theorem response_apply (w : FrameP) (x : ℝ) (v : V2) :
    response w x v = v 0 • sample (w 0) x + v 1 • sample (w 1) x := rfl

theorem row_norm {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (f : V2 →L[ℝ] (Fin n → ℝ)) (a b : Fin n → ℝ)
    (eq : ∀ v, f v = v 0 • a + v 1 • b)
    (h : ∀ i, |a i| + |b i| ≤ M) : ‖f‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  rw [eq]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,mul_comm |v 0|,mul_comm |v 1|]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (coord2 v 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (coord2 v 1) (abs_nonneg _))

theorem response_norm {w : FrameP} (hw : ∀ j, Good 136 (w j))
    {x : ℝ} (hx : x ∈ Icc 0 1) {Z : ℝ} (hz : 0 ≤ Z)
    (hc : ∀ i, Signed.cap 56 (w 0 i) 0 + Signed.cap 56 (w 1 i) 0 ≤ Z) :
    ‖response w x‖ ≤ Z := by
  apply row_norm hz _ _ _ (response_apply w x)
  intro i
  exact (add_le_add (Signed.unshifted (hw 0 i).1 hx grid_pos)
    (Signed.unshifted (hw 1 i).1 hx grid_pos)).trans (hc i)

def unitScale : ℝ := 2 * (grid:ℝ)^3
theorem unitScale_pos : 0 < unitScale :=
  mul_pos (by norm_num) (pow_pos grid_pos _)

theorem real_rhs (y dy : VectorP) (x : ℝ) (i : Fin 4) :
    value (rhs Q y dy i) x =
      rhs (grid:ℝ) (fun j => value (y j) x) (fun j => value (dy j) x) i := by
  fin_cases i <;> simp [value,rhs,eval₂_pow,Q,grid]

theorem real_var (y w dw : VectorP) (x : ℝ) (i : Fin 4) :
    value (varRhs Q y w dw i) x =
      varRhs (grid:ℝ) (fun j => value (y j) x) (fun j => value (w j) x)
        (fun j => value (dw j) x) i := by
  fin_cases i <;> simp [value,varRhs,eval₂_pow,Q,grid]

theorem nominal_formula (y dy : VectorP) (x : ℝ) (i : Fin 4) :
    head4 (motion (sample y x) - sample dy x) i =
      value (rhs Q y dy i) x / unitScale := by
  rw [real_rhs,map_sub]
  have h := grid_pos
  fin_cases i <;> simp [motion,head4,sample,Signed.scale,rhs,unitScale] <;>
    field_simp <;> ring!

theorem variation_formula (y w dw : VectorP) (x : ℝ) (i : Fin 4) :
    (tangent (sample y x) (sample w x) - head4 (sample dw x)) i =
      value (varRhs Q y w dw i) x / unitScale := by
  rw [real_var]
  have h := grid_pos
  fin_cases i <;> simp [tangent,head4,sample,Signed.scale,varRhs,unitScale] <;>
    field_simp <;> ring!

end LengthGrowth.RotatingFront.Short.Packed
