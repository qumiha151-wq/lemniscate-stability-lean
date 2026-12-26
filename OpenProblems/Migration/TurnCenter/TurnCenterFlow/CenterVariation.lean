import TurnCenterFlow.ManyTurnSupport
import LengthGrowth.ActualFlow.WeightedEnergyVariation

/-! # First variation of the signed center in the original material coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace MigrationGeometry.Flow.TurnCenter
namespace Actual

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n t s a b x y u v h k r : ℝ}

namespace Motion

variable {D : Set ℝ} (w : ActualFlow.SmoothPeriodicImmersion D)

def raw (l : ℂ →L[ℝ] ℝ) (x : ℝ → ℂ) (P : ℝ) :=
  ∫ u in 0..P, l (x u)*(ActualFlow.curvature x u*ActualFlow.speed x u)

def loss (l : ℂ →L[ℝ] ℝ) (x : ℝ → ℂ) (u : ℝ) :=
  ActualFlow.curvature x u*ActualFlow.force x u*l (ActualFlow.normal x u)*ActualFlow.speed x u

def row (l : ℂ →L[ℝ] ℝ) (t u : ℝ) :=
  l (w.position t u)*deriv (w.velocityGradientNormal t) u-loss l (w.position t) u

theorem raw_deriv (hf : w.IsNormalFEF) (l : ℂ →L[ℝ] ℝ) (ht : t∈D) :
    HasDerivAt (fun t => raw l (w.position t) w.period)
      (∫ u in 0..w.period, row w l t u) t := by
  have z : ContDiffOn ℝ ∞ (fun x : ℝ×ℝ => l (w.position x.1 x.2)) (D ×ˢ univ) :=
    l.contDiff.comp_contDiffOn w.joint_smooth
  have j := ActualFlow.hasDerivAt_intervalIntegral_of_jointC1 (a:=0) (b:=w.period)
    (F:=fun t u => l (w.position t u)*(ActualFlow.curvature (w.position t) u*
      ActualFlow.speed (w.position t) u)) w.time_open
      ((z.mul (w.curvature_joint_smooth.mul w.speed_joint_smooth)).of_le (by simp)) ht
  apply j.congr_deriv
  apply intervalIntegral.integral_congr
  intro u _
  have d : HasDerivAt (fun x => l (w.position x u))
      (-ActualFlow.force (w.position t) u*l (ActualFlow.normal (w.position t) u)) t := by
    simpa only [Function.comp_def,←Complex.ofReal_neg,←Complex.real_smul,map_smul,smul_eq_mul]
      using l.hasFDerivAt.comp_hasDerivAt t (hf t ht u)
  have a := ActualFlow.joint_smooth_time_hasDerivAt w.time_open
    (f:=fun x => ActualFlow.curvature (w.position x)) w.curvature_joint_smooth ht u
  have b := ActualFlow.joint_smooth_time_hasDerivAt w.time_open
    (f:=fun x => ActualFlow.speed (w.position x)) w.speed_joint_smooth ht u
  dsimp only
  refine (d.mul (a.mul b)).deriv.trans ?_
  simp only [row,loss,Pi.mul_apply]
  linear_combination l (w.position t u)*w.curvature_metric_time_identity ht u

end Motion

end

/-! ## Both integrations by parts as one periodic derivative -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n t s a b x y u v h k r : ℝ}

namespace Motion

variable {D : Set ℝ} (w : ActualFlow.SmoothPeriodicImmersion D)

theorem row_integral (hf : w.IsNormalFEF) (l : ℂ →L[ℝ] ℝ) (ht : t∈D) :
    (∫ u in 0..w.period, row w l t u) = -2*(∫ u in 0..w.period, loss l (w.position t) u) := by
  let x := w.position t
  let F := ActualFlow.force x
  let A := ActualFlow.arcDerivative x F
  let T (u) := l (ActualFlow.tangent x u)
  let Z (u) := T u*F u - l (x u)*A u
  have reg := w.immersion t ht
  have sm := w.position_slice_smooth ht
  have per := w.periodic t ht
  have cF := ActualFlow.force_smooth sm reg
  have cA := ActualFlow.arcDerivative_smooth sm reg cF
  have cg := ActualFlow.speed_smooth sm reg
  have cT := ActualFlow.tangent_smooth sm reg
  have cn := ActualFlow.normal_smooth sm reg
  have ck := ActualFlow.curvature_smooth sm reg
  have cl : Continuous (loss l (w.position t)) := by unfold loss;fun_prop
  have cZ : ContDiff ℝ ∞ Z := by dsimp only [Z,T,F,A,x];fun_prop
  have dZ := (contDiff_infty_iff_deriv.mp cZ).2.continuous
  have ps := ActualFlow.arcDerivative_periodic sm per (cF.differentiable (by simp))
    (ActualFlow.force_periodic sm reg per)
  have pz : Function.Periodic Z w.period := by
    intro s
    simp only [Z,T,A,F,x,per s,ActualFlow.tangent_periodic sm per s,
      ActualFlow.force_periodic sm reg per s,ps s]
  have eq : Z w.period=Z 0 := by simpa only [zero_add] using pz 0
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=w.period)
    (fun u _ => (cZ.differentiable (by simp) u).hasDerivAt) (dZ.intervalIntegrable _ _)
  rw [eq,sub_self] at hz
  have v : w.velocityGradientNormal t = fun u => -A u :=
    funext fun u => (w.arcTurn_frameRate hf ht u).1
  have m (u) : row w l t u = deriv Z u - 2*loss l (w.position t) u := by
    have hx : HasDerivAt (fun u => l (x u)) (ActualFlow.speed x u*T u) u := by
      simpa only [Function.comp_def,map_smul,smul_eq_mul] using
        l.hasFDerivAt.comp_hasDerivAt u (ActualFlow.position_hasDerivAt sm reg u)
    have hT : HasDerivAt T
        (ActualFlow.speed x u*ActualFlow.curvature x u*l (ActualFlow.normal x u)) u := by
      simpa only [T,Function.comp_def,←Complex.real_smul,map_smul,smul_eq_mul] using
        l.hasFDerivAt.comp_hasDerivAt u (ActualFlow.tangent_hasDerivAt sm reg u)
    have hF : HasDerivAt F (ActualFlow.speed x u*A u) u :=
      ActualFlow.hasDerivAt_speed_smul_arcDerivative reg (cF.differentiable (by simp)) u
    have hA : HasDerivAt A (deriv A u) u := (cA.differentiable (by simp) u).hasDerivAt
    have h := (hT.mul hF).sub (hx.mul hA)
    rw [row,v,show deriv (fun u => -A u) u=_ from hA.neg.deriv,show deriv Z u=_ from h.deriv]
    dsimp only [loss,x,F]
    ring
  simp_rw [m]
  rw [intervalIntegral.integral_sub (dZ.intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,hz]
  ring

end Motion

end

/-! ## Continuity at the initial time and the first variation -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n t s a b x y u v h k r : ℝ}

namespace Motion

/-- Divide the signed first curvature moment by the signed total turn. -/
def center (c : ForwardImmersion) (n t : ℝ) : ℂ :=
  (2*π*n)⁻¹ • ∫ u in 0..c.period, (ActualFlow.curvature (c.position t) u*
    ActualFlow.speed (c.position t) u) • c.position t u

def radius (c : ForwardImmersion) (n t : ℝ) := 2*π*|n|/(2*c.energy t)

theorem center_proj (ht : 0≤t) (e : ℂ) :
    inner ℝ e (center c n t) = raw (innerSL ℝ e) (c.position t) c.period/(2*π*n) := by
  let x := c.position t
  let f (u) := (ActualFlow.curvature x u*ActualFlow.speed x u) • x u
  have s := c.position_slice_smooth ht
  have k := (ActualFlow.curvature_smooth s (c.immersion t ht)).continuous
  have g := (ActualFlow.speed_smooth s (c.immersion t ht)).continuous
  have cf : Continuous f := (k.mul g).smul s.continuous
  rw [center,real_inner_smul_right,←div_eq_inv_mul]
  congr 1
  change innerSL ℝ e (∫ u in 0..c.period, f u) = _
  rw [←(innerSL ℝ e).intervalIntegral_comp_comm (cf.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [f,x,innerSL_apply_apply,real_inner_smul_right,mul_comm]

theorem raw_cont (c : ForwardImmersion) (l : ℂ →L[ℝ] ℝ) :
    ContinuousOn (fun t => raw l (c.position t) c.period) (Ici 0) := by
  let F (z : ℝ×ℝ) := l (c.position z.1 z.2)*(ActualFlow.curvature (c.position z.1) z.2*
    ActualFlow.speed (c.position z.1) z.2)
  have i : ContinuousOn (fun z : ℝ×ℝ => c.position z.1 z.2) (Ici 0 ×ˢ univ) := by
    simpa only [iteratedDeriv_zero] using c.spatial_jets_continuous 0 (by decide)
  have z : ContinuousOn F (Ici 0 ×ˢ univ) :=
    (l.continuous.comp_continuousOn i).mul (c.curvature_continuousOn.mul c.speed_continuousOn)
  let f (t u : ℝ) := F (max 0 t,u)
  have g : Continuous f.uncurry := z.comp_continuous
    (show Continuous (fun x : ℝ×ℝ => (max 0 x.1,x.2)) by fun_prop)
    (fun x => ⟨mem_Ici.mpr (le_max_left 0 x.1),mem_univ _⟩)
  have w := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) (f:=f) (s:=fun _ => c.period) g continuous_const
  apply w.continuousOn.congr
  intro t ht
  simp only [f,max_eq_right (show 0≤t from ht)]
  rfl

theorem proj_cont (c : ForwardImmersion) (n : ℝ) (e : ℂ) :
    ContinuousOn (fun t => inner ℝ e (center c n t)) (Ici 0) :=
  ((raw_cont c (innerSL ℝ e)).div_const (2*π*n)).congr (fun _ ht => center_proj ht e)

theorem radius_cont (c : ForwardImmersion) (n : ℝ) :
    ContinuousOn (radius c n) (Ici 0) :=
  continuousOn_const.div (continuousOn_const.mul c.energy_continuousOn)
    (fun _ ht => mul_ne_zero (by norm_num) (c.energy_pos ht).ne')

theorem first_variation (hf : c.IsNormalFEF) (ht : 0<t) (e : ℂ) :
    HasDerivAt (fun z => inner ℝ e (center c n z))
    ((-2*(∫ u in 0..c.period, loss (innerSL ℝ e) (c.position t) u))/(2*π*n)) t := by
  have i := raw_deriv c.interior (c.interior_isNormalFEF hf) (innerSL ℝ e) ht
  rw [row_integral _ (c.interior_isNormalFEF hf) _ ht] at i
  apply (i.div_const (2*π*n)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact center_proj (le_of_lt hs) e

end Motion

end

end Actual

end MigrationGeometry.Flow.TurnCenter

#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.raw_deriv
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.row_integral
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.proj_cont
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.first_variation
