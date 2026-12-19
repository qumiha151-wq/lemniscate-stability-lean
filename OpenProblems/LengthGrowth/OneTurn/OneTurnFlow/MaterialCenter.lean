import OneTurnFlow.Flux

/-! # The centroid in the given material motion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


variable (l : ℂ →L[ℝ] ℝ)

def moment (X : ℝ → ℂ) (P : ℝ) :=
  ∫ u in (0:ℝ)..P,l (X u)*speed X u

def fluxDensity (X : ℝ → ℂ) (u : ℝ) :=
  (curvature X u*l (X u)-l (normal X u))*ActualFlow.force X u

theorem moment_d {I : Set ℝ} (c : SmoothPeriodicImmersion I) (hf : c.IsNormalFEF)
    {t : ℝ} (ht : t∈I) :
    HasDerivAt (fun x => moment l (c.position x) c.period)
      (∫ u in (0:ℝ)..c.period,fluxDensity l (c.position t) u*speed (c.position t) u) t := by
  have a := hasDerivAt_intervalIntegral_of_jointC1 (a:=0) (b:=c.period)
    (F:=fun x u => l (c.position x u)*speed (c.position x) u) c.time_open
    (((l.contDiff.comp_contDiffOn c.joint_smooth).mul c.speed_joint_smooth).of_le (by simp)) ht
  apply a.congr_deriv
  apply intervalIntegral.integral_congr
  intro u _
  refine ((l.hasFDerivAt.comp_hasDerivAt t (c.position_time_hasDerivAt ht u)).mul
    (c.speed_time_hasDerivAt ht u)).deriv.trans ?_
  simp only [Function.comp_apply]
  rw [c.normal_velocity_eq hf ht u,(c.arcTurn_frameRate hf ht u).2,neg_mul,←Complex.real_smul,
    map_neg,map_smul,smul_eq_mul,fluxDensity]
  ring

variable (g : PeriodicRegularPosition)

theorem arc_normal (s : ℝ) :
    g.closedFrenetCurve.normal s=normal g.position (g.arclengthInverse s) := by
  change Complex.I*deriv g.unitSpeedPosition s=_
  rw [(g.unitSpeedPosition_hasDerivAt s).deriv];rfl

theorem material_moment :
    moment l g.position g.period=g.length*l g.closedFrenetCurve.arclengthCentroid := by
  have hc : Continuous g.closedFrenetCurve.curve :=
    continuous_iff_continuousAt.mpr (fun s => (g.closedFrenetCurve.curve_deriv s).continuousAt)
  rw [moment,←g.integral_comp_inverse (f:=fun x => l (g.position x)) (l.continuous.comp g.smooth.continuous)]
  change (∫ s in (0:ℝ)..g.length,l (g.closedFrenetCurve.curve s))=_
  rw [l.intervalIntegral_comp_comm (hc.intervalIntegrable ..),
    ClosedFrenetCurve.arclengthCentroid,g.closedFrenetCurve_period,map_smul,
    smul_eq_mul,mul_inv_cancel_left₀ (show g.length ≠ 0 from g.closedFrenetCurve.period_pos.ne')]

theorem material_flux :
    (∫ u in (0:ℝ)..g.period,fluxDensity l g.position u*speed g.position u) =
      g.length*drift g.closedFrenetCurve l+l g.closedFrenetCurve.arclengthCentroid*
        materialLengthRate g.position g.period := by
  have a : Continuous (fluxDensity l g.position) :=
    (((curvature_smooth g.smooth g.regular).continuous.mul
      (l.continuous.comp g.smooth.continuous)).sub
        (l.continuous.comp (normal_smooth g.smooth g.regular).continuous)).mul
          (force_smooth g.smooth g.regular).continuous
  rw [←g.integral_comp_inverse a,←g.arclength_integral_curvature_force,
      ←g.closedFrenetCurve_period,←flux_identity]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [arc_normal,g.closedFrenetCurve_curvature,g.closedFrenetCurve_force]
  rfl

variable (c : ForwardImmersion) {t : ℝ}

def meanCoord (c : ForwardImmersion) (t : ℝ) :=
  moment l (c.position t) c.period/c.length t

theorem mean_eq (ht : 0 ≤ t) :
    meanCoord l c t=l (c.regularPositionAt ht).closedFrenetCurve.arclengthCentroid := by
  let g := c.regularPositionAt ht
  change moment l g.position g.period/g.length=_
  rw [material_moment,mul_div_cancel_left₀ _ (show g.length ≠ 0 from g.closedFrenetCurve.period_pos.ne')]

theorem mean_d (hf : c.IsNormalFEF) (ht : 0 < t) :
    HasDerivAt (meanCoord l c) (drift (c.regularPositionAt ht.le).closedFrenetCurve l) t := by
  let g := c.regularPositionAt ht.le
  have a := moment_d l c.interior (c.interior_isNormalFEF hf) (mem_Ioi.mpr ht)
  change HasDerivAt (fun x => moment l (c.position x) c.period)
    (∫ u in (0:ℝ)..g.period,fluxDensity l g.position u*speed g.position u) t at a
  rw [material_flux] at a
  apply (a.div (c.length_hasDerivAt_normal hf ht) (c.length_pos ht.le).ne').congr_deriv
  change ((g.length*drift g.closedFrenetCurve l+l g.closedFrenetCurve.arclengthCentroid*
    c.lengthRate t)*g.length-moment l g.position g.period*c.lengthRate t)/g.length^2=_
  rw [material_moment]
  have u : g.length ≠ 0 := (c.length_pos ht.le).ne'
  field_simp
  ring

end OneTurnFlow

#print axioms OneTurnFlow.mean_d
