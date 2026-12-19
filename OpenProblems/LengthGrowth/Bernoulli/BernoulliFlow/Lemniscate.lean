import BernoulliFlow.Calibration
import SolitonClassification.Minimum.Witness

/-! # The arclength lemniscate and its support -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Model
open ClosedSimilarity
open ClosedSimilarity.BernoulliGeometry hiding tangent curvature speed

def ell := arc (2*π)
def X (s : ℝ) := beta (angle s)
def T (s : ℝ) := BernoulliGeometry.tangent (angle s)
def K (s : ℝ) := BernoulliGeometry.curvature (angle s)
def D1 (s : ℝ) := slope (angle s)

theorem ell_pos : 0<ell := Minimum.clock_pos
theorem X_d (s : ℝ) : HasDerivAt X (T s) s := canonical_dpos s
theorem T_d (s : ℝ) : HasDerivAt T ((K s:ℂ)*(Complex.I*T s)) s := by
  apply (canonical_dtang s).congr_deriv
  rw [K,T];ring
theorem K_d (s : ℝ) : HasDerivAt K (D1 s) s := canonical_dk s
theorem D1_d (s : ℝ) : HasDerivAt D1 (-2/9*K s^3) s := canonical_dv s
theorem X_p : Function.Periodic X ell := by
  intro x;rw [X,X,ell,Minimum.clock_step,Endpoint.beta_period]
theorem T_p : Function.Periodic T ell := by
  intro x;simp only [T,ell,Minimum.clock_step,BernoulliGeometry.tangent,phase,root,cos_add_two_pi]
theorem K_p : Function.Periodic K ell := Minimum.lemniscate.periodic_k
theorem D1_p : Function.Periodic D1 ell := Minimum.lemniscate.periodic_v
theorem unit (s : ℝ) : ‖T s‖=1 := BernoulliGeometry.tangent_unit _

theorem arc_neg (u : ℝ) : arc (-u)= -arc u := by
  have e := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=u) BernoulliGeometry.speed
  have b : (fun s => BernoulliGeometry.speed (-s))=BernoulliGeometry.speed := by
    funext x; simp only [BernoulliGeometry.speed,root,cos_neg]
  rw [b,neg_zero,intervalIntegral.integral_symm (a:=0) (b:=-u)] at e
  exact (neg_eq_iff_eq_neg.mp e.symm)

theorem angle_neg (s : ℝ) : angle (-s)= -angle s := by
  apply arc_strictMono.injective;rw [arc_angle,arc_neg,arc_angle]

theorem X_odd (s : ℝ) : X (-s)= -X s := by
  simp only [X,angle_neg,beta_formula,sin_neg,cos_neg,Complex.ofReal_neg,neg_div]

theorem X_zero : (∫ s in (0:ℝ)..ell,X s)=0 := by
  have a := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=ell) X
  have b := X_p.intervalIntegral_add_eq (-ell) 0
  rw [neg_add_cancel,zero_add] at b
  simp_rw [X_odd,neg_zero,b,intervalIntegral.integral_neg] at a
  exact neg_eq_self.mp a

theorem X_sq (s : ℝ) : ‖X s‖^2=K s^2/9 := by
  have u : ‖phase (angle s)‖^2=1 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,←sq,←sq]
    exact (Minimum.direction_squares _).1
  rw [X,beta,norm_mul,mul_pow,u,mul_one,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,K,BernoulliGeometry.curvature]
  ring

theorem X_support (s : ℝ) : inner ℝ (Complex.I*T s) (X s)= -K s^3/27 := by
  have a := Minimum.support s
  change -(X s).re*(T s).im+(X s).im*(T s).re= -height (angle s)^3 at a
  simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im,K,BernoulliGeometry.curvature]
  linarith only [a]

theorem X_energy : ell*(∫ s in (0:ℝ)..ell,K s^2)=36*π := by
  have a := Minimum.lemniscate_product
  rw [Turning.Physical.bending,Minimum.lemniscate.positionCurvature_eq] at a
  exact a

end Model

end BernoulliFlow

#print axioms BernoulliFlow.Model.X_sq
#print axioms BernoulliFlow.Model.X_energy
#print axioms BernoulliFlow.Model.X_zero
