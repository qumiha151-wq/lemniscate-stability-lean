import LengthGrowth.ActualFlow.JoinCutoff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Fourth order localization for jets of complex-valued functions. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

def cjet (L x : ℝ) (j : ℕ) : ℂ := ↑(iteratedDeriv j (cutoff L) x)

@[simp] theorem cjet_zero (L x : ℝ) : cjet L x 0 = ↑(cutoff L x) := by
  rw [cjet, iteratedDeriv_zero]

/-- The five derivatives of a product, evaluated on arbitrary jet data. -/
def cutJet (L x : ℝ) (u : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![cjet L x 0 * u 0,
    cjet L x 0 * u 1 + cjet L x 1 * u 0,
    cjet L x 0 * u 2 + 2 * cjet L x 1 * u 1 + cjet L x 2 * u 0,
    cjet L x 0 * u 3 + 3 * cjet L x 1 * u 2 + 3 * cjet L x 2 * u 1 + cjet L x 3 * u 0,
    cjet L x 0 * u 4 + 4 * cjet L x 1 * u 3 + 6 * cjet L x 2 * u 2
      + 4 * cjet L x 3 * u 1 + cjet L x 4 * u 0]

private theorem cjet_cast (L : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x => (cutoff L x : ℂ)) = fun x => cjet L x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    unfold cjet
    have h := (contDiff_infty.mp (cutoff_smooth L) (n+1)).differentiable_iteratedDeriv n
      (by exact_mod_cast Nat.lt_succ_self n)
    rw [iteratedDeriv_succ]
    exact (h x).hasDerivAt.ofReal_comp.deriv

theorem cutJet_eq (L x : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 4 f) (i : Fin 5) :
    cutJet L x (fun j => iteratedDeriv j.val f x) i =
      iteratedDeriv i.val (fun y => (cutoff L y : ℂ) * f y) x := by
  have e : (i.val : WithTop ℕ∞) ≤ 4 := by
    exact_mod_cast (show i.val ≤ 4 from Nat.le_of_lt_succ i.isLt)
  have h : ContDiff ℝ i.val (fun y => (cutoff L y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mp (cutoff_smooth L) i.val)
  rw [iteratedDeriv_fun_mul h.contDiffAt (hf.of_le e).contDiffAt]
  simp_rw [cjet_cast]
  fin_cases i <;>
    norm_num [cutJet, Finset.sum_range_succ, Nat.choose]

def applyJet (b : ℝ) (u : Fin 5 → ℂ) : ℂ :=
  -u 4 - (5/2)*u 2 - 2*u 0 + b*u 1

def residual (L w b x : ℝ) (u : Fin 5 → ℂ) : ℂ :=
  ↑(rate L w x) * u 0 + ↑(cutoff L x) * applyJet b u - applyJet b (cutJet L x u)

theorem residual_eq (L w b x : ℝ) (u : Fin 5 → ℂ) :
    residual L w b x u =
      ↑(rate L w x) * u 0 + 4 * (cjet L x 1 * u 3) + 6 * (cjet L x 2 * u 2) +
        4 * (cjet L x 3 * u 1) + cjet L x 4 * u 0 + 5 * (cjet L x 1 * u 1) +
        (5/2) * (cjet L x 2 * u 0) - ↑b * (cjet L x 1 * u 0) := by
  simp [residual, applyJet, cutJet]
  ring

theorem residual_out {L x : ℝ} (hL : 1 ≤ L) (w b : ℝ)
    (hx : x ≤ 11*L/20 ∨ 3*L/4 ≤ x) (u : Fin 5 → ℂ) : residual L w b x u = 0 := by
  have out (n : ℕ) (h : 0 < n) : cjet L x n = 0 := by
    rw [cjet, cutoff_out hL hx h, Complex.ofReal_zero]
  rw [residual_eq, rate_out hL w hx, out 1 (by decide), out 2 (by decide),
    out 3 (by decide), out 4 (by decide)]
  simp

theorem cjet_small {L : ℝ} (hL : 1 ≤ L) (x : ℝ) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 4) :
    ‖cjet L x n‖ ≤ bound / L := by
  rw [cjet, Complex.norm_real, Real.norm_eq_abs]
  exact cutoff_small hL x hn hn'

private theorem add_est {x y : ℂ} {A B : ℝ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) :
    ‖x+y‖ ≤ A+B := (norm_add_le _ _).trans (add_le_add hx hy)

private theorem weight_est {z : ℂ} {B : ℝ} (a : ℂ) (hz : ‖z‖ ≤ B) :
    ‖a*z‖ ≤ ‖a‖ * B := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

theorem residual_bound {L : ℝ} (hL : 1 ≤ L) (w b x : ℝ) (u : Fin 5 → ℂ) :
    ‖residual L w b x u‖ ≤ 24 * bound * (1 + |b| + |w|) / L * ‖u‖ := by
  let T := bound / L * ‖u‖
  have hT : 0 ≤ T := mul_nonneg (div_nonneg bound_nonneg (zero_le_one.trans hL)) (norm_nonneg _)
  have ht : ‖(rate L w x : ℂ) * u 0‖ ≤ |w| * T := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |w| * bound / L * ‖u‖ := mul_le_mul (rate_bound hL w x) (norm_le_pi_norm _ _)
        (norm_nonneg _) (div_nonneg (mul_nonneg (abs_nonneg _) bound_nonneg) (zero_le_one.trans hL))
      _ = _ := by unfold T; ring
  have h (n : ℕ) (i : Fin 5) (hn : 0 < n) (hn' : n ≤ 4) : ‖cjet L x n * u i‖ ≤ T := by
    rw [norm_mul]
    exact mul_le_mul (cjet_small hL x hn hn') (norm_le_pi_norm _ _) (norm_nonneg _)
      (div_nonneg bound_nonneg (zero_le_one.trans hL))
  have h₁ (i : Fin 5) := h 1 i (by decide) (by decide)
  have h₂ (i : Fin 5) := h 2 i (by decide) (by decide)
  have h₃ := h 3 1 (by decide) (by decide)
  have h₄ := h 4 0 (by decide) (by decide)
  have hs := add_est (add_est (add_est (add_est (add_est (add_est ht
    (weight_est 4 (h₁ 3))) (weight_est 6 (h₂ 2))) (weight_est 4 h₃)) h₄)
    (weight_est 5 (h₁ 1))) (weight_est (5/2) (h₂ 0))
  have hb := weight_est (b : ℂ) (h₁ 0)
  rw [residual_eq]
  refine ((norm_sub_le _ _).trans (add_le_add hs hb)).trans ?_
  norm_num [norm_div, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 24 * (1 + |b| + |w|) * T := by
      linarith [mul_nonneg (abs_nonneg b) hT, mul_nonneg (abs_nonneg w) hT]
    _ = _ := by unfold T; ring

#print axioms residual_bound
#print axioms cutJet_eq
#print axioms residual_eq
#print axioms residual_out

end LengthGrowth.RotatingFront.Rows.Join
