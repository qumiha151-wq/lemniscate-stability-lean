import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import LengthGrowth.ElasticStress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory Function Set
open scoped ComplexConjugate

namespace LengthGrowth.TangentTime

def realFlux (x j y : ℂ) : ℝ := (conj x * j * y).re

theorem realFlux_flip (x j y : ℂ) :
    realFlux y (-conj j) x = -realFlux x j y := by
  simp only [realFlux, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

theorem realFlux_antisymmetric {β : Type*} (T : β → ℂ) (J : β → β → ℂ)
    (hJ : ∀ x y, J y x = -conj (J x y)) (x y : β) :
    realFlux (T y) (J y x) (T x) = -realFlux (T x) (J x y) (T y) := by
  rw [hJ x y, realFlux_flip]

theorem tangent_chord_square (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (conj x * y).re - 1 = -(‖y - x‖ ^ 2) / 2 := by
  have h := Complex.normSq_sub y x
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, hx, hy, mul_comm y (conj x)] at h
  linarith

/-- Subtract the affine part of a lifted angular increment. -/
def phaseError (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I)-1-(a:ℂ)*Complex.I

theorem phaseError_conj (a : ℝ) : phaseError (-a)=conj (phaseError a) := by
  simp [phaseError,←Complex.exp_conj,mul_neg,neg_mul]

theorem phaseError_bound (a : ℝ) : ‖phaseError a‖≤3*a^2 := by
  have hn : ‖(a:ℂ)*Complex.I‖=|a| := by simp [Complex.norm_real,Real.norm_eq_abs]
  by_cases h : |a|≤1
  · have q:=Complex.norm_exp_sub_one_sub_id_le (x:=(a:ℂ)*Complex.I) (hn.trans_le h)
    rw [hn,sq_abs] at q
    exact q.trans (by nlinarith only [sq_nonneg a])
  · have h₁:=norm_sub_le (Complex.exp ((a:ℂ)*Complex.I)) 1
    have h₂:=norm_sub_le (Complex.exp ((a:ℂ)*Complex.I)-1) ((a:ℂ)*Complex.I)
    simp only [Complex.norm_exp_ofReal_mul_I,norm_one] at h₁
    rw [hn] at h₂
    have hh : 1 < |a| := lt_of_not_ge h
    have hs:=mul_le_mul_of_nonneg_right hh.le (abs_nonneg a)
    rw [one_mul,←sq,sq_abs] at hs
    unfold phaseError
    linarith

theorem phaseError_antisymmetric (a : ℝ) (j : ℂ) :
    ((-conj j)*phaseError (-a)).re = -(j*phaseError a).re := by
  rw [phaseError_conj,neg_mul,←map_mul]
  simp

variable {β : Type*} [MeasurableSpace β]

theorem antisymmetric_square_integral (μ : Measure β) [SFinite μ]
    (f : β → β → ℝ) (hi : Integrable (uncurry f) (μ.prod μ))
    (hf : ∀ x y, f y x = -f x y) :
    (∫ x, ∫ y, f x y ∂μ ∂μ) = 0 := by
  have h := integral_integral_swap hi
  have hneg : (∫ y, ∫ x, f x y ∂μ ∂μ) = -(∫ y, ∫ x, f y x ∂μ ∂μ) := by
    calc
      _ = ∫ y, ∫ x, -f y x ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        apply integral_congr_ae
        filter_upwards with x
        exact hf y x
      _ = _ := by simp only [integral_neg]
  linarith

/-- The first measure can be arclength restricted to an interval and the
second arclength on the complement. -/
theorem integral_eq_cross (μ ν : Measure β) [SFinite μ] [SFinite ν]
    (f : β → β → ℝ) (hsq : Integrable (uncurry f) (μ.prod μ))
    (hcross : Integrable (uncurry f) (μ.prod ν))
    (hrow : ∀ x, Integrable (f x) μ ∧ Integrable (f x) ν)
    (hf : ∀ x y, f y x = -f x y) :
    (∫ x, ∫ y, f x y ∂(μ + ν) ∂μ) = (∫ x, ∫ y, f x y ∂ν ∂μ) := by
  calc
    _ = ∫ x, (∫ y, f x y ∂μ) + (∫ y, f x y ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      exact integral_add_measure (hrow x).1 (hrow x).2
    _ = _ := by
      have hi : Integrable (fun x => ∫ y, f x y ∂μ) μ := hsq.integral_prod_left
      have hc : Integrable (fun x => ∫ y, f x y ∂ν) μ := hcross.integral_prod_left
      rw [integral_add hi hc,
        antisymmetric_square_integral μ f hsq hf, zero_add]

def kernelPair (T : β → ℂ) (J : β → β → ℂ) (x y : β) : ℝ :=
  realFlux (T x) (J x y) (T y)

theorem hermitian_flux_eq_cross (μ ν : Measure β) [SFinite μ] [SFinite ν]
    (T : β → ℂ) (J : β → β → ℂ) (hJ : ∀ x y, J y x = -conj (J x y))
    (hsq : Integrable (uncurry (kernelPair T J)) (μ.prod μ))
    (hcross : Integrable (uncurry (kernelPair T J)) (μ.prod ν))
    (hrow : ∀ x, Integrable (kernelPair T J x) μ ∧ Integrable (kernelPair T J x) ν) :
    (∫ x, ∫ y, kernelPair T J x y ∂(μ + ν) ∂μ) =
      (∫ x, ∫ y, kernelPair T J x y ∂ν ∂μ) :=
  integral_eq_cross μ ν _ hsq hcross hrow (realFlux_antisymmetric T J hJ)

def pairing (z w : ℂ) : ℝ := (conj z*w).re

/-- Spatial integration by parts for the exact first variation of a tangent
multiplier. Q is the multiplier applied to the tangent. The assumed primitive
has derivative Q dotted with the arclength derivative of the tangent. -/
theorem tangent_variation_integral (c : ClosedFrenetCurve) (ell : ℝ)
    (F G v b : ℝ→ℝ) (Q Q₁ : ℝ→ℂ)
    (dF : ∀s, HasDerivAt F (G s) s) (cG : Continuous G)
    (dQ : ∀s, HasDerivAt Q (Q₁ s) s) (cQ₁ : Continuous Q₁)
    (dv : ∀s, HasDerivAt v (ell-c.curvature s*F s) s)
    (db : ∀s, HasDerivAt b (c.curvature s*pairing (c.normal s) (Q s)) s)
    (pF : F c.period=F 0) (pv : v c.period=v 0) (pb : b c.period=b 0)
    (pQ : Q c.period=Q 0) (mb : (∫s in 0..c.period,b s)=0) :
    (∫s in 0..c.period, (-G s+v s*c.curvature s)*pairing (c.normal s) (Q s)) =
    ∫s in 0..c.period,F s*(pairing (c.normal s) (Q₁ s)+
        c.curvature s*(b s-pairing (c.tangent s) (Q s))) := by
  let X := fun s=>pairing (c.normal s) (Q s)
  let Y := fun s=>pairing (c.tangent s) (Q s)
  let Z := fun s=>pairing (c.normal s) (Q₁ s)
  have dx (s) : HasDerivAt X (Z s-c.curvature s*Y s) s := by
    have q := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (((c.normal_deriv s).star).mul (dQ s))
    apply q.congr_deriv
    change (conj (-(c.curvature s:ℂ)*c.tangent s)*Q s+conj (c.normal s)*Q₁ s).re=_
    simp [Z,Y,pairing,Complex.mul_re]
    ring
  let flux := fun s=> -(F s*X s)+v s*b s
  let lhs := fun s=>(-G s+v s*c.curvature s)*X s
  let rhs := fun s=>F s*(Z s+c.curvature s*(b s-Y s))
  have df (s) : HasDerivAt flux (lhs s-rhs s+ell*b s) s := by
    apply ((((dF s).mul (dx s)).neg).add ((dv s).mul (db s))).congr_deriv
    change -(G s*X s+F s*(Z s-c.curvature s*Y s))+
      ((ell-c.curvature s*F s)*b s+v s*(c.curvature s*X s))=_
    dsimp only [lhs,rhs]
    ring
  have cF := continuous_iff_continuousAt.mpr fun u=>(dF u).continuousAt
  have cQ := continuous_iff_continuousAt.mpr fun u=>(dQ u).continuousAt
  have cv := continuous_iff_continuousAt.mpr fun u=>(dv u).continuousAt
  have cb := continuous_iff_continuousAt.mpr fun u=>(db u).continuousAt
  have ct:=c.tangent_continuous
  have ck:=c.curvature_continuous
  have cn := continuous_iff_continuousAt.mpr fun u=>(c.normal_deriv u).continuousAt
  have cx := continuous_iff_continuousAt.mpr fun u=>(dx u).continuousAt
  have cl : Continuous lhs := by dsimp only [lhs]; fun_prop
  have cr : Continuous rhs := by dsimp only [rhs,Z,Y,pairing]; fun_prop
  have cm : Continuous (fun s=>ell*b s) := continuous_const.mul cb
  have cd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=c.period)
    (fun s _ => df s) (((cl.sub cr).add cm).intervalIntegrable ..)
  have px : X c.period=X 0 := by
    have t : c.tangent c.period=c.tangent 0 := by simpa using c.tangent_periodic 0
    simp only [X,ClosedFrenetCurve.normal,t,pQ]
  have ep : flux c.period=flux 0 := by simp only [flux,pF,px,pv,pb]
  rw [ep,sub_self,intervalIntegral.integral_add (f:=fun s=>lhs s-rhs s) (g:=fun s=>ell*b s) ((cl.sub cr).intervalIntegrable ..)
    (cm.intervalIntegrable ..),intervalIntegral.integral_sub (cl.intervalIntegrable ..)
    (cr.intervalIntegrable ..),intervalIntegral.integral_const_mul,mb,mul_zero,add_zero] at cd
  exact sub_eq_zero.mp cd

#print axioms hermitian_flux_eq_cross
#print axioms tangent_chord_square
#print axioms phaseError_bound
#print axioms phaseError_antisymmetric
#print axioms tangent_variation_integral

end LengthGrowth.TangentTime
