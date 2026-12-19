import BernoulliFlow.Lemniscate

/-! # All sizes, orientations and choices of the arclength base point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open Model

/-- A positive scale, a unit complex multiplier and an arclength offset. -/
structure Copy where
  r : ℝ
  pos : 0<r
  u : ℂ
  unit : ‖u‖=1
  offset : ℝ

namespace Copy
variable (a : Copy)
def arg (s : ℝ) := s/a.r+a.offset

theorem arg_d (s : ℝ) : HasDerivAt a.arg a.r⁻¹ s := by
  apply (((hasDerivAt_id' s).div_const a.r).add_const a.offset).congr_deriv
  exact one_div _

theorem arg_add (s : ℝ) : a.arg (s+a.r*ell)=a.arg s+ell := by
  rw [arg,arg,add_div,mul_div_cancel_left₀ _ a.pos.ne']
  ring

def path : ClosedFrenetCurve where
  period := a.r*ell
  period_pos := mul_pos a.pos ell_pos
  curve s := (a.r:ℂ)*(a.u*X (a.arg s))
  tangent s := a.u*T (a.arg s)
  curvature s := K (a.arg s)/a.r
  curvature₁ s := D1 (a.arg s)/a.r^2
  curvature₂ s := -2/9*K (a.arg s)^3/a.r^3
  curve_periodic := by intro x;dsimp only;rw [arg_add,X_p]
  tangent_periodic := by intro x;dsimp only;rw [arg_add,T_p]
  curvature_periodic := by intro x;dsimp only;rw [arg_add,K_p]
  curvature₁_periodic := by intro x;dsimp only;rw [arg_add,D1_p]
  curve_deriv s := by
    apply ((((X_d (a.arg s)).scomp s (a.arg_d s)).const_mul a.u).const_mul (a.r:ℂ)).congr_deriv
    rw [Complex.real_smul,Complex.ofReal_inv]
    have v := Complex.ofReal_ne_zero.mpr a.pos.ne'
    field_simp
  tangent_deriv s := by
    apply (((Model.T_d (a.arg s)).scomp s (a.arg_d s)).const_mul a.u).congr_deriv
    rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_div]
    ring
  curvature_deriv s := by
    apply (((K_d (a.arg s)).comp s (a.arg_d s)).div_const a.r).congr_deriv
    ring
  curvature₁_deriv s := by
    apply (((D1_d (a.arg s)).comp s (a.arg_d s)).div_const (a.r^2)).congr_deriv
    ring
  curvature₂_continuous := by
    have k := continuous_iff_continuousAt.mpr (fun x => (K_d x).continuousAt)
    have j := continuous_iff_continuousAt.mpr (fun x => (a.arg_d x).continuousAt)
    fun_prop
  tangent_unit s := by rw [norm_mul,a.unit,Model.unit,one_mul]

theorem remeasure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (pf : Function.Periodic f ell) :
    (∫ s in (0:ℝ)..(a.r*ell),f (a.arg s))=a.r • (∫ s in (0:ℝ)..ell,f s) := by
  have j := intervalIntegral.integral_comp_div (a:=(0:ℝ)) (b:=a.r*ell)
    (fun x => f (x+a.offset)) a.pos.ne'
  rw [zero_div,mul_div_cancel_left₀ _ a.pos.ne',intervalIntegral.integral_comp_add_right,
    zero_add,add_comm ell a.offset,pf.intervalIntegral_add_eq a.offset 0,zero_add] at j
  exact j

theorem path_center : a.path.arclengthCentroid=0 := by
  change (a.r*ell)⁻¹ • (∫ s in (0:ℝ)..a.r*ell,(a.r:ℂ)*(a.u*X (a.arg s)))=0
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    a.remeasure X_p,X_zero,smul_zero,mul_zero,mul_zero,smul_zero]

theorem path_energy : 2*a.path.energy*a.path.period=36*π := by
  change 2*((∫ s in (0:ℝ)..a.r*ell,(K (a.arg s)/a.r)^2)/2)*(a.r*ell)=_
  have k : Function.Periodic (fun x => K x^2) ell := fun s => congrArg (·^2) (K_p s)
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div,a.remeasure k,smul_eq_mul,←X_energy]
  field_simp [a.pos.ne']

end Copy

end BernoulliFlow

#print axioms BernoulliFlow.Copy.path_center
#print axioms BernoulliFlow.Copy.path_energy
