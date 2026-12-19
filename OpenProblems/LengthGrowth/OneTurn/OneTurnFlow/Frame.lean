import OneTurnFlow.Phase

/-! # Uniform bounds for tangents and positions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


variable (p : ClosedFrenetCurve) {S x : ℝ}

def residual (p : ClosedFrenetCurve) (S x : ℝ) := unitT p x*rot (-S) x

theorem residual_d (S x : ℝ) :
    HasDerivAt (residual p S) (((unitK p x:ℂ)-S)*(Complex.I*residual p S x)) x := by
  apply ((unitT_d p x).mul (rot_d (-S) x)).congr_deriv
  rw [Complex.ofReal_neg,residual]
  ring

theorem residual_norm (S x : ℝ) : ‖residual p S x‖=1 := by
  rw [residual,norm_mul,unitT_norm,rot_norm,one_mul]

theorem tangent_error (h : (∫ s in (0:ℝ)..p.period,p.curvature s)=S)
    (hx : x∈Icc (0:ℝ) 1) : ‖unitT p x-circleT p S x‖ ≤ √(excess p S) := by
  have cr := continuous_iff_continuousAt.mpr (fun u => (residual_d p S u).continuousAt)
  have ck := unitK_c p
  have b := interval_oscillation_le (residual_d p S) (by fun_prop) hx
    (mem_Icc.mpr ⟨le_refl 0,zero_le_one⟩)
  have e (y : ℝ) : ‖((unitK p y:ℂ)-S)*(Complex.I*residual p S y)‖=|S-unitK p y| := by
    rw [norm_mul,norm_mul,Complex.norm_I,residual_norm,one_mul,mul_one,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  simp_rw [e] at b
  have k : (∫ y in (0:ℝ)..1,|S-unitK p y|) ≤ √(excess p S) := by
    have a := interval_integral_mul_sq_le (continuous_const (y:=S) |>.sub ck).abs
      (continuous_const (y:=(1:ℝ))) zero_le_one
    simp only [mul_one,sq_abs,one_pow,intervalIntegral.integral_const,sub_zero,
      smul_eq_mul,Pi.sub_apply,scaled_error p S h] at a
    exact le_sqrt_of_sq_le a
  have z : rot S x * rot (-S) x=1 := by
    rw [rot,rot,←Complex.exp_add,neg_mul,Complex.ofReal_neg,neg_mul,add_neg_cancel,Complex.exp_zero]
  have t : residual p S 0=p.tangent 0 := by simp [residual,unitT,rot]
  rw [←mul_one ‖_ - _‖,←rot_norm (-S) x,←norm_mul,sub_mul,circleT,mul_assoc _ (rot S x),z,mul_one,←t]
  exact b.trans k

theorem position_error (h : (∫ s in (0:ℝ)..p.period,p.curvature s)=S) (sn : S≠0)
    (hx : x∈Icc (0:ℝ) 1) :
    ‖unitCurve p x-circle p S x‖ ≤
      ‖p.arclengthCentroid‖/p.period + 2*√(excess p S)/|S| := by
  have lp := p.period_pos
  have i : p.period*x ∈ Icc 0 p.period :=
    ⟨mul_nonneg lp.le hx.1,mul_le_of_le_one_right lp.le hx.2⟩
  have a : ‖p.period⁻¹ • radiusError p S (p.period*x)‖ ≤ √(excess p S) := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos lp,inv_mul_le_iff₀ lp]
    exact radius_bound p h i
  have b : ‖Complex.I*(unitT p x-circleT p S x)‖ ≤ √(excess p S) := by
    rw [norm_mul,Complex.norm_I,one_mul]
    exact tangent_error p h hx
  have e : S • ((unitCurve p x-circle p S x)-p.period⁻¹ • p.arclengthCentroid)=
      p.period⁻¹ • radiusError p S (p.period*x)-Complex.I*(unitT p x-circleT p S x) := by
    simp only [circle,unitCurve,radiusError,ClosedFrenetCurve.normal,unitT,centerVec,
      Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_inv]
    have v := Complex.ofReal_ne_zero.mpr lp.ne'
    have j := Complex.ofReal_ne_zero.mpr sn
    field_simp
    ring
  have w : ‖(unitCurve p x-circle p S x)-p.period⁻¹ • p.arclengthCentroid‖ ≤
      2*√(excess p S)/|S| := by
    rw [le_div_iff₀ (abs_pos.mpr sn),mul_comm,←Real.norm_eq_abs,←norm_smul,e]
    exact (norm_sub_le ..).trans ((add_le_add a b).trans_eq (two_mul _).symm)
  have c := norm_sub_le (unitCurve p x-circle p S x-p.period⁻¹ • p.arclengthCentroid)
      (-(p.period⁻¹ • p.arclengthCentroid))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos lp,inv_mul_eq_div,add_comm] at c
  exact c.trans (add_le_add le_rfl w)

end OneTurnFlow

#print axioms OneTurnFlow.position_error
#print axioms OneTurnFlow.tangent_error
