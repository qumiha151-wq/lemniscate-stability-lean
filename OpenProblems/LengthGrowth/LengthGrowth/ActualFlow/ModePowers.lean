import LengthGrowth.ActualFlow.ModeInitial
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Vanishing mixed sine modes persist under multiplication by a
polynomial in cos(πz). The lower shift at index zero reverses sign. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

private theorem mode_lower_shift (i : ℕ) (z : ℝ) :
    Real.sin ((mode_freq i - Real.pi)*z) =
      (if i = 0 then (-1:ℝ) else 1) * Real.sin (mode_freq (i-1)*z) := by
  cases i with
  | zero =>
    rw [show mode_freq 0 - Real.pi = -mode_freq 0 by unfold mode_freq; ring]
    simp
  | succ n =>
    rw [show mode_freq (n+1) - Real.pi = mode_freq n by unfold mode_freq; push_cast; ring]
    simp

theorem mode_cos_shift (i : ℕ) (z : ℝ) :
    Real.cos (Real.pi*z) * Real.sin (mode_freq i*z) =
      (1/2) * (Real.sin (mode_freq (i+1)*z) +
        (if i = 0 then (-1:ℝ) else 1) * Real.sin (mode_freq (i-1)*z)) := by
  rw [← mode_lower_shift,
    show mode_freq (i+1) = mode_freq i + Real.pi by unfold mode_freq; push_cast; ring,
    add_mul,sub_mul,Real.sin_add,Real.sin_sub]
  ring

private def ModeVanish (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ i, modePair f (fun z => Real.sin (mode_freq i*z)) = 0

variable {f g : ℝ → ℝ}

private theorem ModeVanish.integrable (h : ModeVanish f) (i : ℕ) :
    Integrable (fun z => f z * Real.sin (mode_freq i*z)) (endMeasure 1) :=
  (read_mem h.1 1).integrable_mul (read_mem (by fun_prop) 1)

private theorem ModeVanish.add (h : ModeVanish f) (k : ModeVanish g) :
    ModeVanish (fun z => f z + g z) := by
  refine ⟨h.1.add k.1,fun i => ?_⟩
  unfold modePair
  simp only [add_mul]
  rw [integral_add (h.integrable i) (k.integrable i)]
  exact (congrArg₂ (· + ·) (h.2 i) (k.2 i)).trans (add_zero 0)

private theorem ModeVanish.mul_const (h : ModeVanish f) (c : ℝ) :
    ModeVanish (fun z => f z * c) := by
  refine ⟨h.1.mul continuous_const,fun i => ?_⟩
  have hz := h.2 i
  unfold modePair at hz ⊢
  simp only [mul_right_comm (f _) c]
  rw [integral_mul_const,hz,zero_mul]

private theorem ModeVanish.mul_cos (h : ModeVanish f) :
    ModeVanish (fun z => f z * Real.cos (Real.pi*z)) := by
  refine ⟨h.1.mul (by fun_prop),fun i => ?_⟩
  let c : ℝ := if i = 0 then -1 else 1
  have he (z : ℝ) : f z * Real.cos (Real.pi*z) * Real.sin (mode_freq i*z) =
      (1/2) * (f z * Real.sin (mode_freq (i+1)*z) +
        c * (f z * Real.sin (mode_freq (i-1)*z))) := by
    rw [mul_assoc,mode_cos_shift]
    unfold c
    ring
  have ha := h.2 (i+1)
  have hb := h.2 (i-1)
  unfold modePair at ha hb ⊢
  simp only [he]
  rw [integral_const_mul,integral_add (h.integrable _) ((h.integrable _).const_mul c),
    integral_const_mul,ha,hb]
  ring

private theorem ModeVanish.mul_poly (h : ModeVanish f) (P : Polynomial ℝ) :
    ModeVanish (fun z => f z * P.eval (Real.cos (Real.pi*z))) := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.eval_C]
    exact h.mul_const a
  | add p q hp hq =>
    simp only [Polynomial.eval_add,mul_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simpa only [Polynomial.eval_mul,Polynomial.eval_X,mul_assoc] using ih.mul_cos

theorem mode_powers_at (hf : Continuous f)
    (h : ∀ i, modePair f (fun z => Real.sin (mode_freq i*z)) = 0)
    (P : Polynomial ℝ) (i : ℕ) :
    (∫ z in Ioc (0:ℝ) 1, (f z * Real.sin (mode_freq i*z)) * P.eval (Real.cos (Real.pi*z))) = 0 := by
  have hv : ModeVanish f := ⟨hf,h⟩
  refine Eq.trans ?_ ((hv.mul_poly P).2 i)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => mul_right_comm _ _ _

theorem mode_powers (hf : Continuous f)
    (h : ∀ i, modePair f (fun z => Real.sin (mode_freq i*z)) = 0)
    (P : Polynomial ℝ) :
    (∫ z in Ioc (0:ℝ) 1, (f z * Real.sin (mode_freq 0*z)) * P.eval (Real.cos (Real.pi*z))) = 0 :=
  mode_powers_at hf h P 0

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_cos_shift
#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_powers_at
#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_powers
