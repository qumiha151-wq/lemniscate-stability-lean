import Migration.Carrier.MatchedFlow.ActualReference
import Migration.Carrier.RelativeGraph.DiskComparison
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A globally smooth arclength lift for an ordinary free motion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LengthFrame

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}

abbrev Smooth (F : ℝ → ℝ → E) := ContDiff ℝ ∞ (Function.uncurry F)
def dt (F : ℝ → ℝ → E) (t x : ℝ) := deriv (fun v => F v x) t
def ds (F : ℝ → ℝ → E) (t : ℝ) := deriv (F t)

namespace Smooth
variable (h : Smooth F)
include h

theorem row (t : ℝ) : ContDiff ℝ ∞ (F t) :=
  h.comp (f:=fun x => (t,x)) (contDiff_const.prodMk contDiff_id)

theorem space (t x : ℝ) : HasDerivAt (F t) (ds F t x) x :=
  ((row h t).differentiable (by simp) x).hasDerivAt

theorem time (t x : ℝ) : HasDerivAt (fun v => F v x) (dt F t x) t :=
  (partial_t (h.differentiable (by simp) (t,x))).differentiableAt.hasDerivAt

theorem space_smooth : Smooth (ds F) := by
  have e : Function.uncurry (ds F) =
      fun z => fderiv ℝ (Function.uncurry F) z (0,1) := by
    funext ⟨t,x⟩
    exact (partial_q (h.differentiable (by simp) (t,x))).deriv
  rw [Smooth,e]
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem time_smooth : Smooth (dt F) := by
  have e : Function.uncurry (dt F) =
      fun z => fderiv ℝ (Function.uncurry F) z (1,0) := by
    funext ⟨t,x⟩
    exact (partial_t (h.differentiable (by simp) (t,x))).deriv
  rw [Smooth,e]
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem evaluate {u : ℝ → ℝ} (p : HasDerivAt u a t) :
    HasDerivAt (fun v => F v (u v)) (dt F t (u t)+a • ds F t (u t)) t := by
  have d := h.differentiable (by simp) (t,u t)
  apply (d.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk p)).congr_deriv
  rw [total d (time h t _) (space h t _)]
  simp

theorem primitive : Smooth (fun t x => ∫ y in (0:ℝ)..x, F t y) := by
  apply contDiff_infty.mpr
  intro j
  have k : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => F y.1.1 y.2) :=
    h.comp (f:=fun y : (ℝ × ℝ) × ℝ => (y.1.1,y.2)) ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact Smoothing.finite_integral (contDiff_infty.mp k j) contDiff_const contDiff_snd

end Smooth

end

/-! ## A smooth positive extension of the arclength density -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}

/-- Add a flat positive term to the squared speed only for negative
time. We never require the given extension to be immersed there. -/
def metric (X : ℝ → ℝ → ℂ) (t x : ℝ) :=
  Real.sqrt (‖ds X t x‖^2 + expNegInvGlue (-t))
def distance (X : ℝ → ℝ → ℂ) (t x : ℝ) := ∫ y in (0:ℝ)..x, metric X t y
def perimeter (X : ℝ → ℝ → ℂ) (t : ℝ) := distance X t (2*π)
def label (X : ℝ → ℝ → ℂ) (t : ℝ) := Function.invFun (distance X t)
def unitCurve (X : ℝ → ℝ → ℂ) (t : ℝ) := X t ∘ label X t

theorem metric_eq (i : 0≤t) (X : ℝ → ℝ → ℂ) : metric X t=Flow.speed (X t) := by
  funext x
  rw [metric,expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr i),add_zero,
    Real.sqrt_sq (norm_nonneg _)]
  rfl

variable (h : Forward γ X)
include h

theorem speed_pos (t x : ℝ) : 0<‖ds X t x‖^2 + expNegInvGlue (-t) := by
  rcases le_or_gt 0 t with u|u
  · exact add_pos_of_pos_of_nonneg
      (pow_pos (norm_pos_iff.mpr (h.immersed t u x)) _) (expNegInvGlue.nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (expNegInvGlue.pos_of_pos (neg_pos.mpr u))

theorem metric_pos (t x : ℝ) : 0<metric X t x := Real.sqrt_pos.mpr (speed_pos h t x)

theorem metric_smooth : Smooth (metric X) :=
  (((Smooth.space_smooth h.smooth).norm_sq ℝ).add
    (expNegInvGlue.contDiff.comp contDiff_fst.neg)).sqrt (fun y => (speed_pos h y.1 y.2).ne')

theorem metric_period (t : ℝ) : Function.Periodic (metric X t) (2*π) := by
  intro x
  simp only [metric,ds,ArcGauge.cyclic_d (h.cycle t) x]

theorem distance_smooth : Smooth (distance X) :=
  Smooth.primitive (metric_smooth h)

theorem distance_x (t x : ℝ) : HasDerivAt (distance X t) (metric X t x) x := by
  have c := (Smooth.row (metric_smooth h) t).continuous
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

end

/-! ## The global increasing lift of arclength and its inverse -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
variable (h : Forward γ X)
include h

theorem perimeter_smooth : ContDiff ℝ ∞ (perimeter X) :=
  (distance_smooth h).comp (f:=fun t => (t,2*π)) (contDiff_id.prodMk contDiff_const)

theorem distance_strict (t : ℝ) : StrictMono (distance X t) :=
  strictMono_of_deriv_pos fun x => by rw [(distance_x h t x).deriv]; exact metric_pos h t x

omit h in
theorem distance_zero (X : ℝ → ℝ → ℂ) (t : ℝ) : distance X t 0=0 := by simp [distance]

theorem perimeter_pos (t : ℝ) : 0<perimeter X t := by
  simpa only [distance_zero,perimeter] using distance_strict h t ArcGauge.cycle_pos

theorem distance_period (t x : ℝ) :
    distance X t (x+2*π)=distance X t x+perimeter X t := by
  have c := (Smooth.row (metric_smooth h) t).continuous
  unfold perimeter distance
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 x)
    (c.intervalIntegrable x (x+2*π)),(metric_period h t).intervalIntegral_add_eq x 0,zero_add]

theorem distance_onto (t : ℝ) : Function.Surjective (distance X t) := by
  let a := 2*π/perimeter X t
  have p : 0<a := div_pos ArcGauge.cycle_pos (perimeter_pos h t)
  have c := (Smooth.row (distance_smooth h) t).continuous
  have e := ArcGauge.onto_lift (f:=fun x => distance X t x*a) (c.mul continuous_const) (by
    intro x
    rw [distance_period h t x,add_mul]
    unfold a
    rw [mul_div_cancel₀ _ (perimeter_pos h t).ne'])
  intro y
  obtain ⟨x,v⟩ := e (y*a)
  exact ⟨x,mul_right_cancel₀ p.ne' v⟩

theorem label_distance (t x : ℝ) : label X t (distance X t x)=x :=
  Function.leftInverse_invFun (distance_strict h t).injective x
theorem distance_label (t s : ℝ) : distance X t (label X t s)=s :=
  Function.rightInverse_invFun (distance_onto h t) s
theorem label_zero (t : ℝ) : label X t 0=0 := by
  simpa only [distance_zero] using label_distance h t 0

theorem label_period (t s : ℝ) :
    label X t (s+perimeter X t)=label X t s+2*π := by
  apply (distance_strict h t).injective
  rw [distance_label h,distance_period h,distance_label h]

theorem unit_cycle (t : ℝ) : Function.Periodic (unitCurve X t) (perimeter X t) := by
  intro s
  rw [unitCurve,Function.comp_apply,label_period h,h.cycle t]
  rfl

end

/-! ## Jointly smooth inversion, including the initial slice -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
variable (h : Forward γ X)
include h

theorem label_smooth : Smooth (label X) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,s⟩
  let x := label X t s
  let F := lift (distance X)
  let D := triangular (dt (distance X) t x) (metric X t x) (metric_pos h t x).ne'
  have c : ContDiffAt ℝ ∞ F (t,x) :=
    contDiffAt_fst.prodMk (distance_smooth h).contDiffAt
  have l := c.differentiableAt (by simp)
  have d : HasFDerivAt F (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t,x) := by
    apply l.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    rw [total l ((hasDerivAt_id' t).prodMk (Smooth.time (distance_smooth h) t x))
      ((hasDerivAt_const x t).prodMk (distance_x h t x))]
    change _ = (v.1,dt (distance X) t x*v.1+metric X t x*v.2)
    simp [Prod.smul_mk,mul_comm]
  have i : LeftInvOn (lift (label X)) F univ :=
    fun z _ => Prod.ext rfl (label_distance h z.1 z.2)
  have k := (MaterialPhase.inverse c d univ_mem i).2.1
  rw [show F (t,x)=(t,s) from Prod.ext rfl (distance_label h t s)] at k
  exact k.snd

theorem label_s (t s : ℝ) : HasDerivAt (label X t) (metric X t (label X t s))⁻¹ s := by
  have a := Smooth.space (label_smooth h) t s
  have p := ((distance_x h t (label X t s)).comp s a).deriv
  rw [show distance X t ∘ label X t = id from funext (distance_label h t),deriv_id] at p
  apply a.congr_deriv
  exact eq_inv_of_mul_eq_one_right p.symm

theorem label_increasing (t s : ℝ) : 0<deriv (label X t) s := by
  rw [(label_s h t s).deriv]
  exact inv_pos.mpr (metric_pos h t _)

theorem curve_smooth : Smooth (unitCurve X) :=
  h.smooth.comp (f:=lift (label X)) (contDiff_fst.prodMk (label_smooth h))

theorem curve_distance (t x : ℝ) : unitCurve X t (distance X t x)=X t x := by
  rw [unitCurve,Function.comp_apply,label_distance h]

end

/-! ## Unit speed, tangent and force in the new labels -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
variable (h : Forward γ X)
include h

theorem curve_s (i : 0≤t) (s : ℝ) :
    HasDerivAt (unitCurve X t) (Flow.tangent (X t) (label X t s)) s := by
  apply ((Smooth.space h.smooth t _).scomp s (label_s h t s)).congr_deriv
  rw [metric_eq i]
  rfl

theorem curve_unit (i : 0≤t) (s : ℝ) : ‖ds (unitCurve X) t s‖=1 := by
  rw [ds,(curve_s h i s).deriv,Flow.tangent,Flow.arcDerivative,Flow.speed,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h.immersed t i _))]

theorem unit_parameter (i : 0≤t) : Flow.speed (unitCurve X t) = fun _ => 1 :=
  funext (curve_unit h i)

theorem unit_derivative (i : 0≤t) : Flow.tangent (unitCurve X t) = ds (unitCurve X) t := by
  funext x
  rw [Flow.tangent,Flow.arcDerivative,unit_parameter h i]
  simp [ds]

theorem frame_change (i : 0≤t) :
    Flow.tangent (unitCurve X t) = Flow.tangent (X t) ∘ label X t ∧
    Flow.normal (unitCurve X t) = Flow.normal (X t) ∘ label X t ∧
    Flow.force (unitCurve X t) = Flow.force (X t) ∘ label X t :=
  RestartDuhamel.AngleRecovery.finite_relabel_force
    ((Smooth.row h.smooth t).of_le (by decide)) (h.immersed t i)
    ((Smooth.row (label_smooth h) t).differentiable (by simp)) (label_increasing h t)

theorem frame_bend (i : 0≤t) :
    Flow.curvature (unitCurve X t) = Flow.curvature (X t) ∘ label X t := by
  have d := contDiff_infty_iff_deriv.mp (Smooth.row h.smooth t)
  have u : ContDiff ℝ ∞ (Flow.tangent (X t)) :=
    ((d.2.norm ℝ (h.immersed t i)).inv fun x => norm_ne_zero_iff.mpr (h.immersed t i x)).smul d.2
  funext s
  have p := ((u.differentiable (by simp) _).hasDerivAt.scomp s (label_s h t s)).deriv
  rw [Function.comp_apply,Flow.curvature,Flow.curvature,(frame_change h i).1,p,
    unit_parameter h i,Function.comp_apply,metric_eq i,div_one]
  rw [mul_smul_comm,Complex.smul_im,smul_eq_mul,div_eq_inv_mul]

end

/-! ## The geometric velocity law commutes with a moving change of labels -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}

theorem orthogonal (z : ℂ) : inner ℝ (Complex.I*z) z=0 := by
  change (z*conj (Complex.I*z)).re=0
  simp
  ring

theorem normal_orthogonal (γ : ℝ → ℂ) (x : ℝ) :
    inner ℝ (Flow.normal γ x) (deriv γ x)=0 := by
  rw [Flow.normal,Flow.tangent,Flow.arcDerivative,mul_smul_comm,real_inner_smul_left,orthogonal,mul_zero]

variable (h : Forward γ X)
include h

/-- The time-dependent inverse contributes a tangent vector only. -/
theorem unit_free (i : 0≤t) (s : ℝ) :
    inner ℝ (Flow.normal (unitCurve X t) s) (dt (unitCurve X) t s) +
      Flow.force (unitCurve X t) s=0 := by
  have l := (Smooth.evaluate h.smooth (Smooth.time (label_smooth h) t s)).deriv
  change dt (unitCurve X) t s = _ at l
  rw [(frame_change h i).2.1,(frame_change h i).2.2,Function.comp_apply,
    Function.comp_apply,l,inner_add_right,real_inner_smul_right,ds,normal_orthogonal,
    mul_zero,add_zero]
  exact h.free t i (label X t s)

theorem all_labels (t : ℝ) : Set.range (unitCurve X t)=Set.range (X t) := by
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨label X t s,rfl⟩
  rintro ⟨s,rfl⟩
  exact ⟨distance X t s,curve_distance h t s⟩

end

/-! ## Changing variables for an arbitrary arclength integrand -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
variable (h : Forward γ X)
include h

theorem integrate (i : 0≤t) (f : ℝ → ℝ) :
    (∫ s in (0:ℝ)..perimeter X t, f s) =
      ∫ x in (0:ℝ)..2*π, f (distance X t x)*Flow.speed (X t) x := by
  have c := (Smooth.row (distance_smooth h) t).continuous
  have a := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g:=f)
    (a:=0) (b:=2*π) c.continuousOn (fun x _ => distance_x h t x)
    (fun x _ => (metric_pos h t x).le)
  rw [distance_zero,metric_eq i] at a
  exact a.symm

theorem integrate_start (f g : ℝ → ℝ) (e : ∀ x, f (distance X 0 x)=g x) :
    (∫ s in (0:ℝ)..perimeter X 0, f s) = ∫ x in (0:ℝ)..2*π, g x*Flow.speed γ x := by
  rw [integrate h le_rfl]
  simp only [e,h.start]

end

end LengthFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LengthFrame.Smooth.evaluate
#print axioms MigrationGeometry.Carrier.LengthFrame.Smooth.primitive
#print axioms MigrationGeometry.Carrier.LengthFrame.metric_smooth
#print axioms MigrationGeometry.Carrier.LengthFrame.distance_smooth
#print axioms MigrationGeometry.Carrier.LengthFrame.distance_onto
#print axioms MigrationGeometry.Carrier.LengthFrame.label_period
#print axioms MigrationGeometry.Carrier.LengthFrame.unit_cycle
#print axioms MigrationGeometry.Carrier.LengthFrame.label_smooth
#print axioms MigrationGeometry.Carrier.LengthFrame.label_s
#print axioms MigrationGeometry.Carrier.LengthFrame.curve_distance
#print axioms MigrationGeometry.Carrier.LengthFrame.curve_unit
#print axioms MigrationGeometry.Carrier.LengthFrame.frame_bend
#print axioms MigrationGeometry.Carrier.LengthFrame.frame_change
#print axioms MigrationGeometry.Carrier.LengthFrame.unit_free
#print axioms MigrationGeometry.Carrier.LengthFrame.all_labels
#print axioms MigrationGeometry.Carrier.LengthFrame.integrate_start
