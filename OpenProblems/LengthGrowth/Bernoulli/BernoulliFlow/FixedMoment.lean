import BernoulliFlow.Scales

/-! # Differentiating a material second moment with a frozen center -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open OneTurnFlow

def fixed (z : ℂ) (X : ℝ → ℂ) (L : ℝ) :=
  ∫ u in (0:ℝ)..L,‖X u-z‖^2*speed X u

def density (z : ℂ) (X : ℝ → ℂ) (u : ℝ) :=
  force X u*(curvature X u*‖X u-z‖^2-2*inner ℝ (normal X u) (X u-z))

theorem fixed_d (z : ℂ) {I : Set ℝ} (c : SmoothPeriodicImmersion I)
    (hf : c.IsNormalFEF) {t : ℝ} (ht : t∈I) :
    HasDerivAt (fun x => fixed z (c.position x) c.period)
      (∫ u in (0:ℝ)..c.period,density z (c.position t) u*speed (c.position t) u) t := by
  have m : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c.position p.1 p.2-z) (I ×ˢ univ) :=
    c.joint_smooth.sub contDiffOn_const
  have d := hasDerivAt_intervalIntegral_of_jointC1 (a:=0) (b:=c.period)
    (F:=fun x u => ‖c.position x u-z‖^2*speed (c.position x) u)
    c.time_open (((m.norm_sq ℝ).mul c.speed_joint_smooth).of_le (by simp)) ht
  apply d.congr_deriv
  apply intervalIntegral.integral_congr
  intro u _
  refine ((((c.position_time_hasDerivAt ht u).sub_const z).norm_sq).mul
    (c.speed_time_hasDerivAt ht u)).deriv.trans ?_
  rw [c.normal_velocity_eq hf ht u,(c.arcTurn_frameRate hf ht u).2,
    neg_mul,inner_neg_right,←Complex.real_smul,real_inner_smul_right,real_inner_comm]
  dsimp only [density]
  ring

def response (p : ClosedFrenetCurve) := ∫ s in (0:ℝ)..p.period,p.force s*W p s

theorem response_eq (g : PeriodicRegularPosition) :
    (∫ u in (0:ℝ)..g.period,
      density g.closedFrenetCurve.arclengthCentroid g.position u*speed g.position u)=
    response g.closedFrenetCurve := by
  have f := (force_smooth g.smooth g.regular).continuous
  have k := (curvature_smooth g.smooth g.regular).continuous
  have n := (normal_smooth g.smooth g.regular).continuous
  have x := g.smooth.continuous
  have h : Continuous (density g.closedFrenetCurve.arclengthCentroid g.position) := by
    unfold density;fun_prop
  rw [←g.integral_comp_inverse h,response,g.closedFrenetCurve_period]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [W,P,r2,centerVec]
  rw [arc_normal,g.closedFrenetCurve_force,g.closedFrenetCurve_curvature]
  rfl

theorem center_linear (p : ClosedFrenetCurve) (z : ℂ) :
    (∫ s in (0:ℝ)..p.period,inner ℝ z (centerVec p s))=0 := by
  have a := (innerSL ℝ z).intervalIntegral_comp_comm
    ((center_c p).intervalIntegrable (μ:=volume) 0 p.period)
  rw [center_zero,map_zero] at a
  exact a

theorem parallel_axis (p : ClosedFrenetCurve) (z : ℂ) :
    (∫ s in (0:ℝ)..p.period,‖p.curve s-z‖^2)=
      inertia p+p.period*‖p.arclengthCentroid-z‖^2 := by
  let b := p.arclengthCentroid-z
  have e (s : ℝ) : ‖p.curve s-z‖^2 = r2 p s+2*inner ℝ b (centerVec p s)+‖b‖^2 := by
    rw [show p.curve s-z=centerVec p s+b by unfold b centerVec;abel,
      norm_add_sq_real,real_inner_comm,r2]
  have k : Continuous (fun s => 2*inner ℝ b (centerVec p s)) :=
    (continuous_const.inner (center_c p)).const_mul _
  simp_rw [e]
  rw [intervalIntegral.integral_add (f:=fun s => r2 p s+2*inner ℝ b (centerVec p s))
      (((r2_c p).add k).intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
    intervalIntegral.integral_add ((r2_c p).intervalIntegrable ..) (k.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,center_linear,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_zero,add_zero]
  rfl

theorem fixed_eq (z : ℂ) (g : PeriodicRegularPosition) :
    fixed z g.position g.period=inertia g.closedFrenetCurve+
      g.length*‖g.closedFrenetCurve.arclengthCentroid-z‖^2 := by
  have a : Continuous (fun s => ‖g.position s-z‖^2) :=
    (g.smooth.continuous.sub continuous_const).norm.pow _
  rw [fixed,←g.integral_comp_inverse a]
  exact parallel_axis g.closedFrenetCurve z

end BernoulliFlow

#print axioms BernoulliFlow.fixed_d
#print axioms BernoulliFlow.response_eq
#print axioms BernoulliFlow.parallel_axis
