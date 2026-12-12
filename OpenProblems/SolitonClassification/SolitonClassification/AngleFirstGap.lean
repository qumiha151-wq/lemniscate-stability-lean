import SolitonClassification.ZeroTurnAngleFloor
import Mathlib.Analysis.Fourier.AddCircle

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.FullPeriod

/-- Squared norm of the first harmonic in normalized integration.
The two coefficients retain arbitrary phase. -/
def firstMass {L : ℝ} (lp : 0 < L) (f : ℝ → ℂ) :=
  ‖fourierCoeffOn lp f 1‖^2 + ‖fourierCoeffOn lp f (-1)‖^2

def meanSquare (L : ℝ) (f : ℝ → ℂ) := L⁻¹ * (∫ s in (0:ℝ)..L,‖f s‖^2)

private def firstPart (F : ℤ → ℝ) (n : ℤ) :=
  (if n = 1 then F 1 else 0) + (if n = -1 then F (-1) else 0)

private theorem first_sum (F : ℤ → ℝ) : HasSum (firstPart F) (F 1 + F (-1)) :=
  (hasSum_ite_eq (1:ℤ) (F 1)).add (hasSum_ite_eq (-1:ℤ) (F (-1)))

private theorem parseval {L : ℝ} (lp : 0 < L) {f : ℝ → ℂ} (cf : Continuous f) :
    HasSum (fun n => ‖fourierCoeffOn lp f n‖^2) (meanSquare L f) := by
  have mem : MemLp f 2 (volume.restrict (Ioc 0 L)) := by
    apply (memLp_two_iff_integrable_sq_norm cf.aestronglyMeasurable).mpr
    exact ((cf.norm.pow 2).intervalIntegrable 0 L).1
  simpa only [sub_zero,smul_eq_mul,meanSquare] using hasSum_sq_fourierCoeffOn lp mem

private theorem mode_identity {L : ℝ} (lp : 0 < L) {f g : ℝ → ℂ}
    (per : f L = f 0) (df : ∀ s, HasDerivAt f (g s) s) (cg : Continuous g)
    {n : ℤ} (hn : n ≠ 0) :
    (2*Real.pi)^2 * (n:ℝ)^2 * ‖fourierCoeffOn lp f n‖^2 =
      L^2 * ‖fourierCoeffOn lp g n‖^2 := by
  have h := fourierCoeffOn_of_hasDerivAt lp hn (fun x _ => df x) (cg.intervalIntegrable _ _)
  rw [per,sub_self,mul_zero,zero_sub] at h
  have eqn := congrArg norm h
  simp only [norm_mul,norm_div,norm_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,Complex.norm_intCast,abs_of_pos lp,abs_of_pos Real.pi_pos,
    Complex.ofReal_zero,sub_zero,Complex.norm_ofNat] at eqn
  have ht : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have prod : ‖fourierCoeffOn lp f n‖ * (2*Real.pi*|(n:ℝ)|) =
      L * ‖fourierCoeffOn lp g n‖ := by
    rw [eqn]
    field_simp [Real.pi_ne_zero, (by linarith : |(n:ℝ)| ≠ 0)]
  have sq := congrArg (fun t : ℝ => t^2) prod
  simp only [mul_pow,sq_abs] at sq
  linarith only [sq]

/-- Parseval with separate weights for the fundamental pair and
all frequencies of absolute index at least two. -/
theorem first_gap {L : ℝ} (lp : 0 < L) {f g : ℝ → ℂ}
    (per : f L = f 0) (df : ∀ s, HasDerivAt f (g s) s) (cg : Continuous g)
    (zero : (∫ s in (0:ℝ)..L,f s) = 0) :
    firstMass lp f ≤ meanSquare L f ∧
    (2*Real.pi)^2 * (4*meanSquare L f - 3*firstMass lp f) ≤
      L * (∫ s in (0:ℝ)..L,‖g s‖^2) := by
  let F := fun n : ℤ => ‖fourierCoeffOn lp f n‖^2
  let G := fun n : ℤ => ‖fourierCoeffOn lp g n‖^2
  let c := (2*Real.pi)^2
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun s => (df s).continuousAt
  have sf : HasSum F (meanSquare L f) := parseval lp cf
  have sg : HasSum G (meanSquare L g) := parseval lp cg
  have sh : HasSum (firstPart F) (firstMass lp f) := first_sum F
  have pos (n : ℤ) : 0 ≤ F n := sq_nonneg _
  have first (n : ℤ) : firstPart F n ≤ F n := by
    by_cases one : n = 1
    · subst n;norm_num [firstPart]
    by_cases neg : n = -1
    · subst n;norm_num [firstPart]
    simpa [firstPart,one,neg] using pos n
  refine ⟨hasSum_le first sh sf,?_⟩
  have point (n : ℤ) : c*(4*F n-3*firstPart F n) ≤ L^2 * G n := by
    by_cases zeroN : n = 0
    · subst n
      have z : fourierCoeffOn lp f 0 = 0 := by
        rw [fourierCoeffOn_eq_integral];simp [zero]
      have h : F 0 = 0 := by simp [F,z]
      have p : 0 ≤ L^2 * G 0 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      simpa [firstPart,h] using p
    have id : c*(n:ℝ)^2*F n = L^2*G n := mode_identity lp per df cg zeroN
    rw [←id]
    by_cases one : n = 1
    · subst n;norm_num [firstPart];linarith
    by_cases neg : n = -1
    · subst n;norm_num [firstPart];linarith
    have high : (4:ℝ) ≤ (n:ℝ)^2 := by
      have bound : (2:ℝ) ≤ |(n:ℝ)| := by
        exact_mod_cast (show (2:ℤ) ≤ |n| by
          rcases le_total 0 n with p|p
          · rw [abs_of_nonneg p];omega
          · rw [abs_of_nonpos p];omega)
      simpa only [sq_abs,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (by norm_num) bound 2
    have res := mul_le_mul_of_nonneg_right high (mul_nonneg (show 0 ≤ c from sq_nonneg _) (pos n))
    simp only [firstPart,if_neg one,if_neg neg,add_zero,mul_zero,sub_zero]
    linarith only [res]
  have total := hasSum_le point (((sf.mul_left 4).sub (sh.mul_left 3)).mul_left c) (sg.mul_left (L^2))
  refine total.trans_eq ?_
  unfold meanSquare
  field_simp

end ClosedSimilarity.FullPeriod
#print axioms ClosedSimilarity.FullPeriod.first_gap
