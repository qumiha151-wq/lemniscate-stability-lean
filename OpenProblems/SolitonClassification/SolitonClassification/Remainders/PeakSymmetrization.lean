import SolitonClassification.Remainders.ObliqueTrial

/-! # Integral bounds for the first three powers on the central comparison arc -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
theorem ellipse_sq (v x : ℝ) : amplitude v x^2=cos x^2+v^2*sin x^2 := by
  rw [amplitude,Complex.sq_norm,Complex.normSq_apply]
  simp [model,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring

theorem ell_nn (v x : ℝ) : 0≤amplitude v x := norm_nonneg _

theorem ell_upper (v x : ℝ) : amplitude v x≤|cos x|+|v| := by
  unfold amplitude model
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one]
  simp only [Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))

theorem ell_cont (v : ℝ) : Continuous (amplitude v) := by
  unfold amplitude model
  fun_prop

theorem ell_even (v x : ℝ) : amplitude v (-x)=amplitude v x := by
  apply (pow_left_inj₀ (ell_nn ..) (ell_nn ..) (by decide : (2:ℕ)≠0)).mp
  rw [ellipse_sq,ellipse_sq,cos_neg,sin_neg,neg_sq]

theorem ell_abs (v x : ℝ) : amplitude |v| x=amplitude v x := by
  apply (pow_left_inj₀ (ell_nn ..) (ell_nn ..) (by decide : (2:ℕ)≠0)).mp
  rw [ellipse_sq,ellipse_sq,sq_abs]

theorem ell_axis (f : Stage p C) : |axis p|≤C := by
  have k := f.cap p₁ 0
  rw [f.start,Complex.ofReal_one,one_mul] at k
  exact (Complex.abs_im_le_norm _).trans k

theorem ell_bound (f : Stage p C) (x : ℝ) : amplitude (axis p) x≤2*C := by
  linarith only [ell_upper (axis p) x,abs_cos_le_one x,ell_axis f,f.large]

end

/-! ## The same comparison controls the first three moments -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
theorem power_mean (hx : 0≤x) (hy : 0≤y) (n : ℕ) :
    ((x+y)/2)^n≤(x^n+y^n)/2 := by
  have e := (convexOn_pow (𝕜:=ℝ) n).2 (show x∈Ici 0 from hx) (show y∈Ici 0 from hy)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  simp only [smul_eq_mul] at e
  rwa [show (x+y)/2=(1/2)*x+(1/2)*y by ring,
    show (x^n+y^n)/2=(1/2)*x^n+(1/2)*y^n by ring]

theorem power_loss (h : n≤3) (c : 1≤C) (u : 0≤x) (v : 0≤y) (k : x≤2*C)
    (l : 0≤b) (m : x≤y+b) : x^n≤y^n+12*C^2*b := by
  rcases le_total x y with f|f
  · exact (pow_le_pow_left₀ u f n).trans (le_add_of_nonneg_right (by positivity))
  have w := abs_pow_sub_pow_le x y n
  rw [abs_of_nonneg (sub_nonneg.mpr f),abs_of_nonneg u,abs_of_nonneg v,max_eq_left f] at w
  have j : x^(n-1)≤(2*C)^2 := (pow_le_pow_left₀ u k _).trans
    (pow_le_pow_right₀ (by linarith only [c]) (by omega))
  have t : (n:ℝ)≤3 := by exact_mod_cast h
  have d := mul_le_mul (mul_le_mul (show x-y≤b by linarith only [m]) t
    (Nat.cast_nonneg n) l) j (pow_nonneg u _) (by positivity)
  linarith only [d,(le_abs_self _).trans w]

theorem pair_moment (f : Stage p C) (h : n≤3) (j : x∈Icc 0 (stopAngle p C)) :
    2*amplitude (axis p) x^n≤(f.side p₁).r x^n+(f.side m₁).r x^n+24*C^2*loss p C x := by
  have a := (f.side p₁).r_nn x
  have b := (f.side m₁).r_nn x
  have w := power_loss h f.large (ell_nn ..) (by positivity) (ell_bound f x)
    (loss_nonneg p f.cp x) (near_mean f j)
  linarith only [w,power_mean a b n]

end

/-! ## Integrating the two signs produces a quadratic error on the truncated arc -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
def ideal (v : ℝ) (n : ℕ) (x : ℝ) := ∫ s in (0:ℝ)..x, amplitude v s^n
def actual (q : Dial) (n : ℕ) (x : ℝ) := ∫ s in (0:ℝ)..x, q.r s^n

theorem loss_i (f : Stage p C) :
    IntervalIntegrable (loss p C) volume 0 (stopAngle p C) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le f.angle_pos.le]
  exact continuousOn_const.add (continuousOn_const.div (Real.continuous_cos.pow 2).continuousOn
    (fun x j => (sq_pos_of_pos (cos_plus j.1 (j.2.trans_lt f.angle_lt))).ne'))

theorem loss_bound (f : Stage p C) :
    (∫ x in (0:ℝ)..stopAngle p C, loss p C x) ≤ 137*C^3*μ p^2 := by
  let t := stopAngle p C
  have r := f.cp
  have s := Excess.mesh_pos p
  have a : 0<cos t := cos_plus f.angle_pos.le f.angle_lt
  have b : μ p≤cos t := f.cosine (right_mem_Icc.mpr f.angle_pos.le)
  let A := 68*C^3*μ p^2
  let B := C*μ p^3
  have d (x : ℝ) (j : x∈uIcc 0 t) :
      HasDerivAt (fun y => A*y+B*tan y) (loss p C x) x := by
    rw [uIcc_of_le f.angle_pos.le] at j
    have q := Real.hasDerivAt_tan (cos_plus j.1 (j.2.trans_lt f.angle_lt)).ne'
    apply ((hasDerivAt_const_mul A).add (q.const_mul B)).congr_deriv
    unfold A B loss
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (loss_i f),Real.tan_zero,
    mul_zero,mul_zero,zero_add,sub_zero,tan_eq_sin_div_cos]
  have u : B*(sin t/cos t)≤C*μ p^2 := by
    rw [←mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by unfold B;positivity)
      (sin_le_one _)) a.le).trans (cube_over s r.le b)
  have w : C≤C^3 := by simpa only [pow_one] using pow_le_pow_right₀ f.large (by decide : 1≤3)
  have y : A*t≤A*2 := mul_le_mul_of_nonneg_left (quarter_bound f.angle_lt) (by unfold A;positivity)
  unfold A at *
  linarith only [u,y,mul_le_mul_of_nonneg_right w (sq_nonneg (μ p))]

theorem middle (f : Stage p C) (h : n≤3) :
    let X := stopAngle p C
    2*ideal (axis p) n X≤actual (f.side p₁) n X+actual (f.side m₁) n X+
      3288*C^5*μ p^2 := by
  let x := stopAngle p C
  have m := ((f.side p₁).r_c.pow n).intervalIntegrable (0:ℝ) x («μ» := volume)
  have k := ((f.side m₁).r_c.pow n).intervalIntegrable (0:ℝ) x («μ» := volume)
  have b := (loss_i f).const_mul (24*C^2)
  have t := (((ell_cont (axis p)).pow n).intervalIntegrable (0:ℝ) x («μ» := volume)).const_mul 2
  have w := intervalIntegral.integral_mono_on f.angle_pos.le t ((m.add k).add b) (fun _ => pair_moment f h)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (m.add k) b,
    intervalIntegral.integral_add m k,intervalIntegral.integral_const_mul] at w
  exact w.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (loss_bound f)
    (by positivity : 0≤24*C^2)).trans_eq (by ring)))

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.ellipse_sq
#print axioms ClosedSimilarity.Limits.Remainders.ell_bound
#print axioms ClosedSimilarity.Limits.Remainders.pair_moment
#print axioms ClosedSimilarity.Limits.Remainders.loss_bound
#print axioms ClosedSimilarity.Limits.Remainders.middle
