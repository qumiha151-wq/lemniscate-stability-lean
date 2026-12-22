import Migration.Carrier.Wiener.CoupledSolve

/-! # A polynomial normal equation with the same first variation at the moving background -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Wiener

section

open Modulation
namespace Polynomial
variable {z a b c : ℂ} {x r : ℝ} {p q : Fields}

def square (z : ℂ) : ℝ := ‖z‖^2

def one (z a : ℂ) := conj z * a

def two (z a b : ℂ) := (square z:ℂ) * one z b - one z a ^ 2

def three (z a b c : ℂ) :=
  (square z:ℂ)^2 * one z c - 3*(square z:ℂ)*one z a*one z b + 2*one z a^3

theorem square_eq (z : ℂ) : (square z:ℂ) = z*conj z := by
  rw [square,Complex.ofReal_pow,Complex.mul_conj']

theorem first_eq (v : z ≠ 0) (a : ℂ) : one z a = (square z:ℂ) * (a/z) := by
  rw [one,square_eq]
  field_simp

theorem second_eq (v : z ≠ 0) (a b : ℂ) :
    two z a b = (square z:ℂ)^2 * first z a b := by
  rw [two,first_eq v,first_eq v,first]
  ring

theorem third_eq (v : z ≠ 0) (a b c : ℂ) :
    three z a b c = (square z:ℂ)^3 * second z a b c := by
  rw [three,first_eq v,first_eq v,first_eq v,second]
  ring

def cubic (x t : ℝ) (q d e : ℂ) :=
  e.im - 3*q.re*d.im - d.re*(t*k x+q.im) + 2*q.re^2*(t*k x+q.im) +
    3/2*t*k x*q.im^2 + q.im^3/2

theorem cubic_eq (x t : ℝ) (q d e : ℂ) :
    cubic x t ((t:ℂ)*q) ((t:ℂ)^2*d) ((t:ℂ)^3*e) = t^3 * rest x q d e := by
  simp only [cubic,rest,← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,add_zero]
  ring

def clear (x : ℝ) (p : Fields) : ℝ :=
  let z := p.1
  let a := p.2.1
  let b := p.2.2.1
  let c := p.2.2.2.1
  let v := p.2.2.2.2
  let t := square z
  transverse x ((t:ℂ)^3 * (weight z * v) - ((3*stress:ℝ):ℂ)*(t:ℂ)^2*conj (one z a)) +
    cubic x t (one z a) (two z a b) (three z a b c)

theorem clear_eq (x : ℝ) (v : p.1 ≠ 0) : clear x p = ‖p.1‖^6 * Modulation.law x p := by
  have u : ‖p.1‖^6 = square p.1 ^ 3 := by unfold square; ring
  simp only [clear,first_eq v,second_eq v,third_eq v,cubic_eq,Modulation.law,u,mul_add]
  congr 1
  rw [← transverse_scale,Complex.ofReal_pow,map_mul,Complex.conj_ofReal]
  congr 1
  ring
end Polynomial

end

/-! ## A polynomial factor preserving the value and first derivative of the physical normalization -/

section

open Modulation
namespace Polynomial
variable {z a b c : ℂ} {x r : ℝ} {p q : Fields}

def factor (z w : ℂ) := 1 - 9*((w-z)*z⁻¹).re

def scale (z : ℂ) (r : ℝ) := (‖z‖^9*r)⁻¹

def test (x : ℝ) (z : ℂ) (r : ℝ) (p : Fields) :=
  scale z r * factor z p.1 * clear x p

theorem factor_self (z : ℂ) : factor z z = 1 := by simp [factor]

theorem safe {w : ℂ} (v : z ≠ 0) (u : ‖(w-z)*z⁻¹‖ ≤ 1/18) :
    w ≠ 0 ∧ 1/2 ≤ factor z w := by
  constructor
  · rintro rfl
    rw [zero_sub,neg_mul,mul_inv_cancel₀ v,norm_neg,norm_one] at u
    norm_num at u
  unfold factor
  have := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans u)
  linarith

theorem zero_iff (v : z ≠ 0) (h : r ≠ 0) (u : ‖(p.1-z)*z⁻¹‖ ≤ 1/18) :
    test x z r p = 0 ↔ Modulation.law x p = 0 := by
  obtain ⟨w,b⟩ := safe v u
  have s : scale z r ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero 9 (norm_ne_zero_iff.mpr v)) h)
  have j := (show 0 < (1:ℝ)/2 by norm_num).trans_le b
  rw [test,clear_eq x w,mul_eq_zero,or_iff_right (mul_ne_zero s j.ne'),
    mul_eq_zero,or_iff_right (pow_ne_zero 6 (norm_ne_zero_iff.mpr w))]

theorem at_base (x r : ℝ) (h : p.1 ≠ 0) :
    test x p.1 r p = (‖p.1‖^3*r)⁻¹ * Modulation.law x p := by
  rw [test,scale,factor_self,mul_one,clear_eq x h]
  rw [show ‖p.1‖^9*r = ‖p.1‖^6 * (‖p.1‖^3*r) by ring,mul_inv,
    mul_right_comm,inv_mul_cancel_left₀ (pow_ne_zero 6 (norm_ne_zero_iff.mpr h))]
  ring

theorem factor_d (z a : ℂ) :
    HasDerivAt (fun t => factor z (path z a t)) (-9 * (a/z).re) 0 := by
  apply (((re_deriv (((path_d z a 0).sub_const z).mul_const z⁻¹)).const_mul 9).const_sub 1).congr_deriv
  rw [div_eq_mul_inv,neg_mul]

theorem norm_d (v : z ≠ 0) (a : ℂ) :
    HasDerivAt (fun t => ‖path z a t‖) ((a/z).re * ‖z‖) 0 := by
  have d := norm_rate (q:=a/z) ((path_d z a 0).congr_deriv
    (by rw [path_zero,div_mul_cancel₀ _ v])) (by rwa [path_zero])
  rwa [path_zero] at d
end Polynomial

end

/-! ## The polynomial first variation equals the normalized geometric one even off equilibrium -/

section

open Modulation
namespace Polynomial
variable {z a b c : ℂ} {x r : ℝ} {p q : Fields}

theorem weight_identity (h : z ≠ 0) (r : ℝ) :
    scale z r * ‖z‖^6 = (‖z‖^3*r)⁻¹ := by
  rw [scale,show ‖z‖^9*r = ‖z‖^6*(‖z‖^3*r) by ring,mul_inv,mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero 6 (norm_ne_zero_iff.mpr h)),one_mul]

theorem linear (x r : ℝ) (v : p.1 ≠ 0) (q : Fields) :
    HasDerivAt (fun t : ℝ => test x p.1 r (p+t • q))
      ((‖p.1‖^3*r)⁻¹ * jac x p q - 3 * test x p.1 r p * (q.1 / p.1).re) 0 := by
  have e (t : ℝ) : (p + t • q).1 = path p.1 q.1 t := by
    simp [path,Complex.real_smul]
  have u := (factor_d p.1 q.1).const_mul (scale p.1 r)
  have f := ((norm_d v q.1).pow 6).mul (jac_path x v q)
  refine ((u.mul f).congr_of_eventuallyEq ?_).congr_deriv ?_
  · have m := (path_d p.1 q.1 0).continuousAt.eventually_ne (by rwa [path_zero] : path p.1 q.1 0 ≠ 0)
    filter_upwards [m] with t h
    rw [test,clear_eq x (by rw [e]; exact h),e]
    rfl
  simp only [Pi.mul_apply,Pi.pow_apply,zero_smul,add_zero,path_zero,factor_self,Nat.cast_ofNat,Nat.reduceSubDiff]
  rw [at_base x r v,← weight_identity v]
  ring

end Polynomial

end

/-! ## Pointwise geometric meaning on the original time slab -/

section

open Modulation
namespace Polynomial
variable {z a b c : ℂ} {x r : ℝ} {p q : Fields}

variable {Y X : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e τ : ℝ}

theorem test_value (d : ContDiff ℝ 4 (X τ)) (h : frame (X τ) x ≠ 0) (r : ℝ) :
    test x (frame (X τ) x) r (fields X τ x) = normalDefect X τ x / r := by
  rw [show frame (X τ) x = (fields X τ x).1 from rfl,at_base x r h,
    ← Reconstruction.Fourth.weighted_law d h,weighted,frame_norm]
  change (‖frame (X τ) x‖^3*r)⁻¹ * (‖frame (X τ) x‖^3*normalDefect X τ x) = _
  rw [mul_inv,mul_right_comm,inv_mul_cancel_left₀ (pow_ne_zero 3 (norm_ne_zero_iff.mpr h)),
    div_eq_mul_inv]

theorem geometric (d : ContDiff ℝ 4 (X τ)) (v : z ≠ 0) (h : r ≠ 0)
    (s : ‖(frame (X τ) x-z)*z⁻¹‖ ≤ 1/18) :
    frame (X τ) x ≠ 0 ∧ (test x z r (fields X τ x) = 0 ↔ normalDefect X τ x = 0) := by
  have w := (safe v s).1
  exact ⟨w,(zero_iff v h s).trans (Reconstruction.Fourth.equilibrium d w)⟩

def evaluate (Y : ℝ → ℝ → ℂ) (u : CellPoint) (p : Fields) :=
  test u.2.1 (Modulation.factor Y u) ‖(sample Y u).z‖ p

variable (h : Control Y J δ) (w : Cyclic Y) (m : Follows Y J)
  (v : e ∈ Icc (-δ) δ) (n : e ≠ 0) (t : slowTime e τ ∈ J)
include h w m v n t

theorem base (x : ℝ) :
    let u := (e,x,slowTime e τ,e*x)
    evaluate Y u (expanded Y u) = e^2 * profile Y u := by
  intro u
  have z := h.full w (p:=u) ⟨v,t⟩
  have a := h.base.track_fields m n t x
  have b : frame (track Y e τ) x = Modulation.factor Y u := congrArg Prod.fst a
  have d := test_value (X:=track Y e) (τ:=τ)
    (Reconstruction.Fourth.finite (smooth_slice (h.base.track_smooth t)) 4)
    (b ▸ z : frame (track Y e τ) x ≠ 0) ‖da Y (slowTime e τ) (e*x)‖
  rw [a,b,h.identity w m v n t x] at d
  exact d

theorem match_derivative (x : ℝ) (q : Fields) :
    let u := (e,x,slowTime e τ,e*x)
    HasDerivAt (fun s : ℝ => evaluate Y u (expanded Y u + s • q)) (original Y u q) 0 := by
  intro u
  have a : u ∈ region J δ := ⟨v,t⟩
  apply (linear x ‖(sample Y u).z‖ (p:=expanded Y u) (h.full w a) q).congr_deriv
  rw [h.original_eq w a,← base h w m v n t x]
  rfl

end Polynomial

end

end Wiener

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.clear_eq
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.safe
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.zero_iff
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.at_base
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.factor_d
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.linear
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.geometric
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.base
#print axioms MigrationGeometry.Carrier.Wiener.Polynomial.match_derivative
