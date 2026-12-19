import BernoulliFlow.FixedMoment
import OneTurnFlow.Recenter

/-! # The centroid contribution vanishes in the actual motion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open OneTurnFlow
variable (c : ForwardImmersion) {t : ℝ}

def center (t : ℝ) : ℂ := (meanCoord Complex.reCLM c t:ℂ)+
  (meanCoord Complex.imCLM c t:ℂ)*Complex.I

theorem center_eq (ht : 0≤t) : center c t=(c.regularPositionAt ht).closedFrenetCurve.arclengthCentroid := by
  rw [center,mean_eq Complex.reCLM c ht,mean_eq Complex.imCLM c ht]
  exact Complex.re_add_im _

theorem center_diff (hf : c.IsNormalFEF) (ht : 0<t) : DifferentiableAt ℝ (center c) t :=
  ((mean_d Complex.reCLM c hf ht).ofReal_comp.add
    ((mean_d Complex.imCLM c hf ht).ofReal_comp.mul_const Complex.I)).differentiableAt

theorem shift_stationary (hf : c.IsNormalFEF) (ht : 0<t) :
    HasDerivAt (fun x => c.length x*‖center c x-center c t‖^2) 0 t := by
  apply ((c.length_hasDerivAt_normal hf ht).mul
    (((center_diff c hf ht).hasDerivAt.sub_const (center c t)).norm_sq)).congr_deriv
  simp

theorem response_d (hf : c.IsNormalFEF) (ht : 0<t) :
    HasDerivAt (fun x => inertia (profile c x)) (response (profile c t)) t := by
  let g := c.regularPositionAt ht.le
  have b := fixed_d (center c t) c.interior (c.interior_isNormalFEF hf) (mem_Ioi.mpr ht)
  change HasDerivAt (fun x => fixed (center c t) (c.position x) c.period)
    (∫ u in (0:ℝ)..g.period,density (center c t) g.position u*speed g.position u) t at b
  have eq : center c t=g.closedFrenetCurve.arclengthCentroid := center_eq c ht.le
  have e : (∫ u in (0:ℝ)..g.period,density (center c t) g.position u*speed g.position u)=
      response (profile c t) := by
    rw [eq,profile_eq c ht.le,response_eq]
  rw [e] at b
  have d := b.sub (shift_stationary c hf ht)
  rw [sub_zero] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with x hx
  rw [Pi.sub_apply,profile_eq c hx.le,center_eq c hx.le]
  let h := c.regularPositionAt hx.le
  change inertia h.closedFrenetCurve=fixed (center c t) h.position h.period-
    h.length*‖h.closedFrenetCurve.arclengthCentroid-center c t‖^2
  rw [fixed_eq,add_sub_cancel_right]

end BernoulliFlow

#print axioms BernoulliFlow.response_d
