import CentroidEscape.Intrinsic.Equations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp

/-! One coefficient determines the exact mean square. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Polynomial Finset Middle

theorem eval_smaller {P Q : ℤ[X]} {B : ℤ} (hb : 2 ≤ B)
    (hm : mass P + mass Q < B/2) (h : P.eval B = Q.eval B) (i : ℕ) :
    P.coeff i ≤ Q.coeff i := by
  by_contra! hc
  let R := (P-Q) * X
  have sm : mass R < B/2 := by
    have hX : mass (X : ℤ[X]) = 1 := by simp [mass]
    exact (mass_mul _ _).trans_lt (by rw [hX,mul_one]; exact (mass_minus P Q).trans_lt hm)
  have hi : R.coeff (i+1) = P.coeff i-Q.coeff i := by
    simp only [R,coeff_mul_X,coeff_sub]
  have hr : R.eval B = 0 := by simp [R,h]
  have ht := coeff_eq R hb (Nat.succ_pos i) sm ((sub_nonneg.mpr hc.le).trans hi.ge)
  have h₀ := coeff_eq (0 : ℤ[X]) hb (Nat.succ_pos i)
    (by simp only [mass,support_zero,sum_empty]; omega) (by simp)
  rw [eval_zero,coeff_zero] at h₀
  rw [hr,hi,←h₀] at ht
  exact hc.ne (sub_eq_zero.mp ht).symm

/-- Evaluation is injective on the stated mass ball, so the witnesses
for different phases necessarily have the very same coefficients. -/
theorem eval_unique {P Q : ℤ[X]} {B : ℤ} (hb : 2 ≤ B)
    (hm : mass P + mass Q < B/2) (h : P.eval B = Q.eval B) : P = Q := by
  ext i
  exact le_antisymm (eval_smaller hb hm h i) (eval_smaller hb (by rwa [add_comm]) h.symm i)

end

section

open Real Polynomial Finset MeasureTheory

theorem turn_real (t : ℝ) (j n : ℕ) :
    (phase t ^ j / phase t ^ n).re = cos (((j:ℝ)-n)*(π-t)) := by
  unfold phase
  rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_sub]
  rw [show (j:ℂ)*(↑(π-t)*Complex.I)-n*(↑(π-t)*Complex.I) =
      (↑(((j:ℝ)-n)*(π-t)) : ℂ)*Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero]

theorem recover (P : ℤ[X]) (t : ℝ) (n : ℕ) (v : ℝ)
    (hv : atC (phase t) P = phase t^n * v) :
    v = ∑ j ∈ P.support, (P.coeff j:ℝ)*cos (((j:ℝ)-n)*(π-t)) := by
  have h : (phase t)^n ≠ 0 := pow_ne_zero n (by unfold phase; exact Complex.exp_ne_zero _)
  have e : (v:ℂ) = atC (phase t) P / phase t^n := by rw [hv,mul_div_cancel_left₀ _ h]
  have a := congrArg Complex.re e
  rw [Complex.ofReal_re,atC,eval₂_eq_sum,sum_def,Finset.sum_div,Complex.re_sum] at a
  rw [a]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc,←turn_real]
  simp

theorem integral_mode (j n : ℕ) :
    (∫ t in (0:ℝ)..π, cos (((j:ℝ)-n)*(π-t))) = if j=n then π else 0 := by
  split
  next h => simp [h]
  next h =>
    let z := (j:ℝ)-n
    have p : z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    let f := fun t => sin (z*(π-t)) / (-z)
    have hf (t : ℝ) : HasDerivAt f (cos (z*(π-t))) t := by
      apply (((((hasDerivAt_id' t).const_sub π).const_mul z).sin).div_const (-z)).congr_deriv
      field_simp
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=(0:ℝ)) (b:=π) (fun t _ => hf t)
      ((show Continuous (fun t => cos (z*(π-t))) by fun_prop).intervalIntegrable ..)
    have hz : sin (z*π) = 0 := by
      simpa only [Int.cast_sub,Int.cast_natCast,z] using sin_int_mul_pi ((j:ℤ)-n)
    change (∫ t in (0:ℝ)..π, cos (z*(π-t))) = 0
    rw [he]
    simp [f,hz]

theorem center_mean (P : ℤ[X]) (n : ℕ) (v : ℝ → ℝ)
    (h : ∀ t, atC (phase t) P = phase t^n * v t) :
    (∫ t in (0:ℝ)..π, v t) = (P.coeff n:ℝ)*π := by
  let q := fun (j : ℕ) (t : ℝ) => (P.coeff j:ℝ)*cos (((j:ℝ)-n)*(π-t))
  have a : v = fun t => ∑ j ∈ P.support, q j t := funext fun t => recover P t n _ (h t)
  have c (j : ℕ) : Continuous (q j) := by unfold q; fun_prop
  rw [a,intervalIntegral.integral_finsetSum (fun j _ => (c j).intervalIntegrable ..)]
  simp only [q,intervalIntegral.integral_const_mul,integral_mode,mul_ite,mul_zero,
    Finset.sum_ite_eq',mem_support_iff]
  split
  · rfl
  next hn => simp [not_ne_iff.mp hn]

end

section

open Real Polynomial Finset MeasureTheory Middle

/-- One central coefficient measures the entire integral. The bound on
the coefficient mass makes the witness independent of the phase. -/
theorem mark_mean {m B u : ℤ} {n : ℕ} {v : ℝ → ℝ}
    (hb : 2 ≤ B) (hm : 2*m < B/2) (hn : 0 < n)
    (v₀ : ∀ t, 0 ≤ v t) (h : ∀ t, Mark B (phase t) n m u (v t)) :
    (∫ t in (0:ℝ)..π, v t) = (↑(((u+B^n/2)/B^n)%B) : ℝ)*π := by
  obtain ⟨P,_,a,b,_,_⟩ := h 0
  have hv : ∀ t, atC (phase t) P = phase t^n * v t := by
    intro t
    obtain ⟨Q,_,c,d,_,e⟩ := h t
    rw [eval_unique hb (by omega) (b.trans d.symm)]
    exact e
  have ha := center_mean P n v hv
  have p := intervalIntegral.integral_nonneg (μ:=volume) pi_pos.le (fun t _ => v₀ t)
  rw [ha] at p
  have hp : 0 ≤ (P.coeff n:ℝ) := nonneg_of_mul_nonneg_left p pi_pos
  have hc := coeff_eq P hb hn (by have := mass_nonneg P; omega) (by exact_mod_cast hp)
  rw [b] at hc
  rw [ha,hc]

theorem parseval {m B u : ℤ} {n : ℕ} {v : ℝ → ℝ}
    (hb : 2 ≤ B) (hm : 2*m^2 < B/2) (hn : 0 < n)
    (h : ∀ t, Mark B (phase t) n m u (v t)) :
    (∫ t in (0:ℝ)..π, (v t)^2) = (digit B n u:ℝ)*π := by
  simpa only [digit,sq] using mark_mean hb hm (by omega : 0 < 2*n)
    (fun t => sq_nonneg (v t)) (fun t => (h t).square)

theorem parseval_scaled {m B u : ℤ} {n : ℕ} {v : ℝ → ℝ} {d : ℝ}
    (hb : 2 ≤ B) (hm : 2*m^2 < B/2) (hn : 0 < n) (hd : d ≠ 0)
    (h : ∀ t, Mark B (phase t) n m u (d*v t)) :
    (∫ t in (0:ℝ)..π, (v t)^2) = (digit B n u:ℝ)*π / d^2 := by
  have a := parseval hb hm hn h
  simp only [mul_pow,intervalIntegral.integral_const_mul] at a
  rw [eq_div_iff (pow_ne_zero _ hd),mul_comm]
  exact a

end

end CentroidEscape.Intrinsic
