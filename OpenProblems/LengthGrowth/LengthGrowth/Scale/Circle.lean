import LengthGrowth.Scale.Intrinsic

/-! The expanding unit circle in material labels. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

namespace Circle

def radius (t : ℝ) := √(√(1+2*max t 0))
def k (t : ℝ) := (radius t)⁻¹
def k3 (t : ℝ) := k t^3/2

theorem rad (t : ℝ) : 0 < radius t := by
  have := le_max_right t 0
  unfold radius
  positivity
theorem rad4 {t : ℝ} (h : 0 ≤ t) : radius t^4 = 1+2*t := by
  unfold radius
  rw [max_eq_left h,show 4=2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]
@[fun_prop] theorem crad : Continuous radius :=
  ((continuous_const.add ((continuous_id.max continuous_const).const_mul _)).sqrt).sqrt
@[fun_prop] theorem ck : Continuous k := crad.inv₀ fun t => (rad t).ne'
@[fun_prop] theorem ck3 : Continuous k3 := (ck.pow 3).div_const _
theorem rk (t : ℝ) : radius t*k t = 1 := mul_inv_cancel₀ (rad t).ne'

theorem dr {t : ℝ} (h : 0 < t) : HasDerivAt radius (k3 t) t := by
  have j := (((hasDerivAt_id' t).const_mul 2).const_add 1)
  have a : 0 < 1+2*t := by positivity
  have z := (j.sqrt a.ne').sqrt (sqrt_pos_of_pos a).ne'
  apply (z.congr_deriv _).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds h] with u hu
    rw [radius,max_eq_left (le_of_lt hu)]
  · unfold k3 k radius
    rw [max_eq_left h.le]
    have b := sqrt_pos_of_pos a
    have c := sqrt_pos_of_pos b
    field_simp
    linarith only [sq_sqrt b.le]

theorem dk {t : ℝ} (h : 0 < t) : HasDerivAt k (-(k3 t*k t^2)) t := by
  apply ((dr h).inv (rad t).ne').congr_deriv
  rw [k,div_eq_mul_inv,inv_pow,neg_mul]

def N (x : ℝ) := Complex.exp (↑(2*π*x) * Complex.I)
def T (x : ℝ) := N x * Complex.I

theorem nu (x : ℝ) : ‖N x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem tu (x : ℝ) : ‖T x‖ = 1 := by rw [T,norm_mul,nu,Complex.norm_I,mul_one]
theorem per : Function.Periodic N 1 := by
  intro x
  unfold N
  rw [show 2*π*(x+1)=2*π*x+2*π by ring,Complex.ofReal_add,add_mul,
    Complex.exp_add,Complex.ofReal_mul 2 π,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,mul_one]
theorem dN (x : ℝ) : HasDerivAt N ((2*π) • T x) x := by
  apply (((hasDerivAt_const_mul (2*π) (x:=x)).ofReal_comp.mul_const Complex.I).cexp).congr_deriv
  rw [Complex.real_smul,T,N,mul_left_comm]
theorem dT (x : ℝ) : HasDerivAt T ((-(2*π)) • N x) x := by
  apply ((dN x).mul_const Complex.I).congr_deriv
  rw [smul_mul_assoc,T,mul_assoc,Complex.I_mul_I,mul_neg_one,smul_neg,neg_smul]
@[fun_prop] theorem cN : Continuous N := continuous_iff_continuousAt.mpr fun x => (dN x).continuousAt
@[fun_prop] theorem cT : Continuous T := continuous_iff_continuousAt.mpr fun x => (dT x).continuousAt
end Circle

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

namespace Circle

def loop (t : ℝ) : Arc ℂ where
  X := fun x => radius t • N x
  T := T
  K := fun x => (-k t) • N x
  W := fun x => (k t^2/2) • T x
  F := fun x => (-k3 t) • N x
  F₁ := fun x => (-k t*k3 t) • T x
  F₂ := fun x => (k t^2*k3 t) • N x
  v := fun _ => 0

def expanding : Family ℂ where
  p := loop
  g := fun t _ => 2*π*radius t
  gt := fun t _ => 2*π*k3 t
  vq := fun _ _ => 0
  Tt := fun _ _ => 0
  Kt := fun t x => (k3 t*k t^2) • N x

theorem e (t x : ℝ) : (loop t).e x = k t^2/2 := by
  simp only [Arc.e,loop,norm_smul,nu,mul_one,Real.norm_eq_abs,sq_abs,neg_sq]

theorem ks (t x : ℝ) : (loop t).Ks x = (-k t^2) • T x := by
  rw [Arc.Ks,e]
  simp only [loop]
  module

theorem slice (t : ℝ) : Immersion (loop t) (expanding.g t) := by
  constructor
  · intro x
    exact congrArg (fun z => radius t • z) (per x)
  · exact tu
  · intro x
    apply ((dN x).const_smul (radius t)).congr_deriv
    rw [smul_smul,mul_comm]
    rfl
  · intro x
    apply (dT x).congr_deriv
    simp only [loop,expanding,smul_smul,mul_neg, mul_assoc, rk, mul_one]
  · intro x
    apply ((dN x).const_smul (-k t)).congr_deriv
    rw [ks]
    simp only [expanding,smul_smul,mul_neg,neg_mul,sq,mul_assoc,← mul_assoc (radius t),rk,one_mul]
    module
  · intro x
    change HasDerivAt (((k t^2/2:ℝ)) • T) _ x
    apply ((dT x).const_smul (k t^2/2:ℝ)).congr_deriv
    simp only [loop,expanding,k3,smul_smul]
    congr 1
    linarith only [congrArg (fun z => z*π*k t^2) (rk t)]
  · intro x
    apply ((dN x).const_smul (-k3 t)).congr_deriv
    simp only [loop,expanding,smul_smul]
    congr 1
    linarith only [congrArg (fun z => z*π*k3 t) (rk t)]
  · intro x
    apply ((dT x).const_smul (-k t*k3 t)).congr_deriv
    simp only [loop,expanding,smul_smul]
    congr 1
    linarith only [congrArg (fun z => z*π*k t*k3 t) (rk t)]

theorem solution : Immortal expanding := by
  intro S hS
  constructor
  · exact hS
  · constructor
    · unfold Joint; simp only [expanding]; fun_prop
    · exact fun t _ => mul_pos (mul_pos (by norm_num) pi_pos) (rad t)
    · exact fun _ _ => rfl
  · exact fun t _ => slice t
  all_goals try (unfold Joint; simp only [expanding,loop]; fun_prop)
  · intro t _ x
    exact hasDerivAt_const ..
  · intro t ht x
    exact (dr ht.1).const_mul _
  · intro t _ x
    exact hasDerivAt_const ..
  · intro t ht x
    have d := ((dk ht.1).neg.smul_const (N x))
    rw [neg_neg] at d
    exact d
  · intro t ht x
    apply ((dr ht.1).smul_const (N x)).congr_deriv
    simp [expanding,Arc.Xv,loop]

theorem formulas (t : ℝ) (ht : 0 ≤ t) :
    expanding.length t = 2*π*radius t ∧ expanding.energy t = π/radius t := by
  have h := solution (t+1) (by linarith)
  have w := h.metric (t:=t) ⟨ht,by linarith⟩
  simp only [Family.length,Family.energy,w]
  change (∫ _x in (0:ℝ)..1, 2*π*radius t) = _ ∧
    (∫ x in (0:ℝ)..1, (loop t).e x * (2*π*radius t)) = _
  simp only [e,intervalIntegral.integral_const,sub_zero,one_smul,true_and,k]
  have := rad t
  field_simp

end Circle

end

end LengthGrowth.Scale
