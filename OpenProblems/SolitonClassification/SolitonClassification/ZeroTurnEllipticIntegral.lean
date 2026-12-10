import SolitonClassification.ZeroTurnScalarPolynomial
import Mathlib.Topology.ContinuousMap.Algebra

noncomputable section
open Real MeasureTheory
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve.ZeroTurnScalar

private abbrev RFn := C(ℝ,ℝ)
private def S : RFn := ⟨sin,continuous_sin⟩

private def integrate : RFn →ₗ[ℝ] ℝ where
  toFun f := ∫x in (0:ℝ)..π/2,f x
  map_add' f g := by
    exact intervalIntegral.integral_add (f.continuous.intervalIntegrable ..) (g.continuous.intervalIntegrable ..)
  map_smul' r f := by
    change (∫x in (0:ℝ)..π/2,r*f x)=r*_
    rw [intervalIntegral.integral_const_mul]

private theorem M0 : (∫x in (0:ℝ)..π/2,sin x^0)=(1/2)*π := by
  norm_num [intervalIntegral.integral_const,smul_eq_mul];ring

private theorem M1 : (∫x in (0:ℝ)..π/2,sin x^2)=(1/4)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 0
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (1:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M0]
  ring

private theorem M2 : (∫x in (0:ℝ)..π/2,sin x^4)=(3/16)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 2
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (3:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M1]
  ring

private theorem M3 : (∫x in (0:ℝ)..π/2,sin x^6)=(5/32)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 4
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (5:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M2]
  ring

private theorem M4 : (∫x in (0:ℝ)..π/2,sin x^8)=(35/256)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 6
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (7:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M3]
  ring

private theorem M5 : (∫x in (0:ℝ)..π/2,sin x^10)=(63/512)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 8
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (9:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M4]
  ring

private theorem M6 : (∫x in (0:ℝ)..π/2,sin x^12)=(231/2048)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 10
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (11:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M5]
  ring

private theorem M7 : (∫x in (0:ℝ)..π/2,sin x^14)=(429/4096)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 12
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (13:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M6]
  ring

private theorem M8 : (∫x in (0:ℝ)..π/2,sin x^16)=(6435/65536)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 14
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (15:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M7]
  ring

private theorem M9 : (∫x in (0:ℝ)..π/2,sin x^18)=(12155/131072)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 16
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (17:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M8]
  ring

private theorem M10 : (∫x in (0:ℝ)..π/2,sin x^20)=(46189/524288)*π := by
  have h:=integral_sin_pow (a:=0) (b:=π/2) 18
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,sin_zero,cos_zero,sin_pi_div_two,
    cos_pi_div_two,zero_pow (by decide : (19:ℕ)≠0),one_pow,zero_mul,mul_zero,sub_zero,
    zero_div,zero_add] at h
  rw [h,M9]
  ring

private def P (m : ℝ) : RFn :=
    (1:ℝ) • (S^0)+
    ((1/2)*m^1-1*m^0) • (S^2)+
    ((3/8)*m^2-(1/2)*m^1) • (S^4)+
    ((5/16)*m^3-(3/8)*m^2) • (S^6)+
    ((35/128)*m^4-(5/16)*m^3) • (S^8)+
    ((63/256)*m^5-(35/128)*m^4) • (S^10)+
    ((231/1024)*m^6-(63/256)*m^5) • (S^12)+
    ((429/2048)*m^7-(231/1024)*m^6) • (S^14)+
    ((6435/32768)*m^8-(429/2048)*m^7) • (S^16)+
    ((12155/65536)*m^9-(6435/32768)*m^8) • (S^18)+
    (0-(12155/65536)*m^9) • (S^20)

private theorem evaluate (m x : ℝ) : P m x=cos x^2*Q (m*sin x^2) := by
  simp only [P,S,Q,ContinuousMap.coe_add,ContinuousMap.coe_pow,ContinuousMap.coe_smul,
    Pi.add_apply,Pi.pow_apply,Pi.smul_apply,ContinuousMap.coe_mk,smul_eq_mul]
  rw [Real.cos_sq']
  ring

private theorem polynomial_integral (m : ℝ) : integrate (P m)=π/4*R m := by
  simp only [P,map_add,map_smul,smul_eq_mul]
  have val (k : ℕ) : integrate (S^k)=(∫x in (0:ℝ)..π/2,sin x^k) := rfl
  simp only [val,M0,M1,M2,M3,M4,M5,M6,M7,M8,M9,M10,R]
  ring

/-- The quarter-period integral of the elliptic weight, in the sine parameter. -/
def ellipticIntegral (m : ℝ) : ℝ := ∫x in (0:ℝ)..π/2,cos x^2/√(1-m*sin x^2)

theorem ellipticIntegral_lower {m : ℝ} (hm : 0≤m) (h1 : m<1) : π/4*R m≤ellipticIntegral m := by
  have pos (x : ℝ) : 0<1-m*sin x^2 := by
    have le : sin x^2≤1 := by nlinarith only [Real.sin_sq_add_cos_sq x,sq_nonneg (cos x)]
    linarith only [mul_le_mul_of_nonneg_left le hm,h1]
  have cont : Continuous (fun x:ℝ=>cos x^2/√(1-m*sin x^2)) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    exact (Real.sqrt_pos.2 (pos x)).ne'
  rw [←polynomial_integral]
  apply intervalIntegral.integral_mono_on (by positivity) ((P m).continuous.intervalIntegrable ..)
    (cont.intervalIntegrable ..)
  intro x _
  rw [evaluate]
  simpa only [div_eq_mul_inv,one_mul] using
    mul_le_mul_of_nonneg_left (Q_lower (mul_nonneg hm (sq_nonneg (sin x))) (by linarith only [pos x])) (sq_nonneg (cos x))

theorem ellipticIntegral_strict {m : ℝ} (hm : 1/2<m) (h1 : m<1) :
    112*(2*m-1)<128*(m*ellipticIntegral m)^2 :=
  scalar_of_lower hm (ellipticIntegral_lower (by linarith) h1)

end ClosedSimilarity.LowBending.ClosedFrenetCurve.ZeroTurnScalar
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.ZeroTurnScalar.ellipticIntegral_strict
