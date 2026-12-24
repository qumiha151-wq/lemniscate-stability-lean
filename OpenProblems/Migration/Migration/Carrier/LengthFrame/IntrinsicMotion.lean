import Migration.Carrier.LengthFrame.ArcCoordinates

/-! # The arclength stress equations for an ordinary geometric flow -/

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
variable {L : ℝ → ℝ} {z v : ℂ}

/-- The geometric unit-speed motion. Its extension to negative times
need be neither immersed nor a solution. -/
structure Uniform (Y : ℝ → ℝ → ℂ) (L : ℝ → ℝ) : Prop where
  curve : Smooth Y
  length : ContDiff ℝ ∞ L
  pos : ∀ t, 0<L t
  cycle : ∀ t, Function.Periodic (Y t) (L t)
  unit : ∀ t, 0≤t → ∀ s, ‖ds Y t s‖=1
  free : ∀ t, 0≤t → ∀ s, inner ℝ (Flow.normal (Y t) s) (dt Y t s)+Flow.force (Y t) s=0

theorem uniform (h : Forward γ X) : Uniform (unitCurve X) (perimeter X) :=
  ⟨curve_smooth h,perimeter_smooth h,perimeter_pos h,unit_cycle h,
    fun _ => curve_unit h,fun _ => unit_free h⟩

def normal (Y : ℝ → ℝ → ℂ) (t s : ℝ) := Complex.I*ds Y t s
def bend (Y : ℝ → ℝ → ℂ) (t s : ℝ) := inner ℝ (normal Y t s) (ds (ds Y) t s)
def force (Y : ℝ → ℝ → ℂ) (t s : ℝ) := ds (ds (bend Y)) t s+(bend Y t s)^3/2

theorem split_frame (h : ‖z‖=1) (v : ℂ) :
    v=(inner ℝ z v:ℂ)*z+(inner ℝ (Complex.I*z) v:ℂ)*(Complex.I*z) := by
  have p : z.re^2+z.im^2=1 := by
    simpa [h,Complex.normSq_apply,pow_two] using (Complex.sq_norm z).symm
  rw [real_pair,real_pair]
  apply Complex.ext <;> simp
  · linear_combination -v.re*p
  linear_combination -v.im*p

theorem turn_only {f : ℝ → ℂ} (b : HasDerivAt f v x)
    (h : ∀ᶠ y in 𝓝 x, ‖f y‖=1) :
    v=(inner ℝ (Complex.I*f x) v:ℂ)*(Complex.I*f x) := by
  have a : HasDerivAt (fun y => ‖f y‖^2) 0 x := by
    apply (hasDerivAt_const x ((1:ℝ)^2)).congr_of_eventuallyEq
    filter_upwards [h] with y e
    rw [e]
  have i : inner ℝ (f x) v=0 := by
    have k := b.norm_sq.unique a
    linarith
  simpa only [i,Complex.ofReal_zero,zero_mul,zero_add] using split_frame h.self_of_nhds v

end

/-! ## The geometric curvature and elastic force of a unit-speed parametrization -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
variable {L : ℝ → ℝ} {z v : ℂ}
namespace Uniform
variable (h : Uniform Y L)
include h

theorem tangent_smooth : Smooth (ds Y) := Smooth.space_smooth h.curve
theorem normal_smooth : Smooth (normal Y) :=
  (contDiff_const (c:=Complex.I)).mul h.tangent_smooth

theorem bend_smooth : Smooth (bend Y) :=
  h.normal_smooth.inner ℝ (Smooth.space_smooth h.tangent_smooth)

theorem force_smooth : Smooth (force Y) :=
  (Smooth.space_smooth (Smooth.space_smooth h.bend_smooth)).add
    ((h.bend_smooth.pow 3).div_const _)

theorem parameter (i : 0≤t) : Flow.speed (Y t)=fun _ => 1 := funext (h.unit _ i)

theorem tangent_eq (i : 0≤t) : Flow.tangent (Y t)=ds Y t := by
  funext x
  simp [Flow.tangent,Flow.arcDerivative,h.parameter i,ds]

theorem normal_eq (i : 0≤t) : Flow.normal (Y t)=normal Y t := by
  funext x
  rw [Flow.normal,h.tangent_eq i]; rfl

theorem bend_eq (i : 0≤t) : Flow.curvature (Y t)=bend Y t := by
  funext x
  rw [Flow.curvature,h.tangent_eq i,h.parameter i,div_one,bend,normal,real_pair]
  simp [ds]
  ring

theorem force_eq (i : 0≤t) : Flow.force (Y t)=force Y t := by
  have a (f : ℝ → ℝ) : Flow.arcDerivative (Y t) f=deriv f := by
    funext x
    simp [Flow.arcDerivative,h.parameter i]
  funext x
  rw [Flow.force,Flow.curvatureSecond,a,Flow.curvatureGradient,a,h.bend_eq i]
  rfl

theorem frenet (i : 0≤t) (s : ℝ) :
    HasDerivAt (ds Y t) ((bend Y t s:ℂ)*normal Y t s) s := by
  have p := Smooth.space h.tangent_smooth t s
  exact p.congr_deriv (turn_only p (Eventually.of_forall (h.unit t i)))

end Uniform

end

/-! ## Agreement with the tangent obtained by integrating curvature -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
variable {L : ℝ → ℝ} {z v : ℂ}
namespace Uniform
variable (h : Uniform Y L)
include h

def jet (t : ℝ) : Stress.Jet where
  k := bend Y t
  dk := ds (bend Y) t
  ddk := ds (ds (bend Y)) t
  d0 := Smooth.space h.bend_smooth t
  d1 := Smooth.space (Smooth.space_smooth h.bend_smooth) t
  c2 := (Smooth.row (Smooth.space_smooth (Smooth.space_smooth h.bend_smooth)) t).continuous

/-- The quotient of the two unit tangents has zero derivative. Fixing
the initial direction recovers the whole tangent, without a phase lift. -/
theorem tangent_recovery (i : 0≤t) (s : ℝ) :
    ds Y t 0*(h.jet t).T s=ds Y t s := by
  have u (x : ℝ) : (h.jet t).T x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [(h.jet t).T_unit]; norm_num)
  have z (x : ℝ) : HasDerivAt (ds Y t / (h.jet t).T) 0 x := by
    apply ((h.frenet i x).div ((h.jet t).T_deriv x) (u x)).congr_deriv
    rw [normal,Stress.Jet.N,show (h.jet t).k x=bend Y t x from rfl]
    ring
  have a := is_const_of_deriv_eq_zero (fun x => (z x).differentiableAt) (fun x => (z x).deriv) s 0
  have b : (h.jet t).T 0=1 := by simp [Stress.Jet.T,Stress.Jet.θ]
  rw [Pi.div_apply,Pi.div_apply,b,div_one] at a
  exact ((div_eq_iff (u s)).mp a).symm

theorem tangent_cont : Stress.Joint (fun t s => ds Y t 0*(h.jet t).T s) := by
  have p : Stress.Joint (fun t s => (h.jet t).θ s) := (Smooth.primitive h.bend_smooth).continuous
  have q : Continuous (fun y : ℝ × ℝ => ds Y y.1 0) :=
    h.tangent_smooth.continuous.comp (continuous_fst.prodMk continuous_const)
  exact q.mul (((Complex.continuous_ofReal.comp p).mul continuous_const).cexp)

end Uniform

end

/-! ## Time differentiation at a fixed fraction of the varying length -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
variable {L : ℝ → ℝ} {z v : ℂ}

def change (L : ℝ → ℝ) (F : ℝ → ℝ → E) (t s : ℝ) :=
  dt (Stress.mat L F) t (s/L t)

theorem period_ds {f : ℝ → E} (c : Function.Periodic f a) :
    Function.Periodic (deriv f) a := by
  intro x
  rw [← deriv_comp_add_const f,show (fun x => f (x+a))=f from funext c]

namespace Uniform
variable (h : Uniform Y L)
include h

theorem pull (d : Smooth F) : Smooth (Stress.mat L F) :=
  d.comp (f:=fun z : ℝ × ℝ => (z.1,z.2*L z.1))
    (contDiff_fst.prodMk (contDiff_snd.mul (h.length.comp contDiff_fst)))

theorem smooth_change (d : Smooth F) : Smooth (change L F) :=
  (Smooth.time_smooth (h.pull d)).comp (f:=fun z : ℝ × ℝ => (z.1,z.2/L z.1))
    (contDiff_fst.prodMk (contDiff_snd.div (h.length.comp contDiff_fst) (fun _ => (h.pos _).ne')))

theorem material (d : Smooth F) (t q : ℝ) :
    HasDerivAt (fun u => Stress.mat L F u q) (Stress.mat L (change L F) t q) t := by
  have v : Stress.mat L (change L F) t q = dt (Stress.mat L F) t q := by
    change dt (Stress.mat L F) t (q*L t/L t) = _
    rw [mul_div_cancel_right₀ _ (h.pos _).ne']
  rw [v]
  exact Smooth.time (h.pull d) t q

theorem change_eq (d : Smooth F) (t s : ℝ) :
    change L F t s = dt F t s + (s/L t*deriv L t) • ds F t s := by
  have e := (Smooth.evaluate d (((h.length.differentiable (by simp)) t).hasDerivAt.const_mul (s/L t))).deriv
  rw [div_mul_cancel₀ _ (h.pos _).ne'] at e
  exact e

theorem periodic_change (c : ∀ t, Function.Periodic (F t) (L t)) (t : ℝ) :
    Function.Periodic (change L F t) (L t) := by
  have a (q : ℝ) : (fun r => Stress.mat L F r (q+1)) = fun r => Stress.mat L F r q := by
    funext r
    rw [Stress.mat,add_mul,one_mul,c r]
    rfl
  intro s
  rw [change,add_div,div_self (h.pos _).ne',dt,a]
  rfl

end Uniform

end

/-! ## The arclength motion and its jointly smooth coefficients -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
variable {L : ℝ → ℝ} {z v : ℂ}

def tangentSpeed (Y : ℝ → ℝ → ℂ) (L : ℝ → ℝ) (t s : ℝ) :=
  inner ℝ (ds Y t s) (change L Y t s)
def spin (Y : ℝ → ℝ → ℂ) (L : ℝ → ℝ) (t s : ℝ) :=
  inner ℝ (normal Y t s) (change L (ds Y) t s)

namespace Uniform
variable (h : Uniform Y L)
include h

def motion : Stress.Motion where
  p := h.jet
  γ := Y
  base t := ds Y t 0
  L := L
  Lt := deriv L
  v := tangentSpeed Y L
  vs := ds (tangentSpeed Y L)
  Fs := ds (force Y)
  Fss := ds (ds (force Y))
  kt := change L (bend Y)
  spin := spin Y L

theorem tangent_speed : Smooth (tangentSpeed Y L) :=
  h.tangent_smooth.inner ℝ (h.smooth_change h.curve)

theorem turn : Smooth (spin Y L) :=
  h.normal_smooth.inner ℝ (h.smooth_change h.tangent_smooth)

theorem frame (i : 0≤t) : h.motion.T t=ds Y t := funext (h.tangent_recovery i)

theorem normal_frame (i : 0≤t) : h.motion.N t=normal Y t := by
  funext s
  rw [Stress.Motion.N,h.frame i]; rfl

theorem pk (t : ℝ) : Function.Periodic (h.motion.K t) (L t) := by
  have p : Function.Periodic (ds Y t) (L t) := period_ds (h.cycle t)
  intro s
  change bend Y t (s+L t)=bend Y t s
  simp only [bend,normal,p s,show ds (ds Y) t (s+L t)=ds (ds Y) t s from period_ds p s]

theorem pv (t : ℝ) : Function.Periodic (tangentSpeed Y L t) (L t) := by
  have p : Function.Periodic (ds Y t) (L t) := period_ds (h.cycle t)
  intro s
  simp only [tangentSpeed,p s,h.periodic_change h.cycle t s]

end Uniform

end

/-! ## Curvature, spin and velocity at fixed normalized arclength -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
variable {L : ℝ → ℝ} {z v : ℂ}
namespace Uniform
variable (h : Uniform Y L)
include h

theorem force_law (i : 0≤t) (s : ℝ) :
    inner ℝ (normal Y t s) (change L Y t s) = -force Y t s := by
  have v := h.free t i s
  rw [h.normal_eq i,h.force_eq i] at v
  rw [h.change_eq h.curve,inner_add_right,real_inner_smul_right,normal,
    orthogonal,mul_zero,add_zero]
  exact eq_neg_of_add_eq_zero_left v

theorem velocity (i : 0≤t) (s : ℝ) :
    change L Y t s=h.motion.vel t s := by
  have v := split_frame (h.unit t i s) (change L Y t s)
  rw [Stress.Motion.vel,h.frame i,h.normal_frame i]
  change _=(tangentSpeed Y L t s:ℂ)*ds Y t s-(force Y t s:ℂ)*normal Y t s
  rw [show Complex.I * ds Y t s=normal Y t s from rfl,h.force_law i,
    Complex.ofReal_neg,neg_mul,←sub_eq_add_neg] at v
  exact v

theorem free_velocity (i : 0≤t) (q : ℝ) :
    HasDerivAt (fun u => Stress.mat L Y u q) (Stress.mat L h.motion.vel t q) t := by
  apply (h.material h.curve t q).congr_deriv
  exact h.velocity i _

theorem turn_velocity (i : 0<t) (q : ℝ) :
    HasDerivAt (fun u => Stress.mat L h.motion.T u q) (Stress.mat L h.motion.turn t q) t := by
  have a := h.material h.tangent_smooth t q
  have b := turn_only a (by
    filter_upwards [eventually_gt_nhds i] with y e
    exact h.unit y e.le _)
  apply (a.congr_of_eventuallyEq ?_).congr_deriv
  · simp only [Stress.mat,Stress.Motion.turn,h.normal_frame i.le]
    exact b
  filter_upwards [eventually_gt_nhds i] with y e
  rw [Stress.mat,h.frame e.le]
  rfl

end Uniform

end

/-! ## All hypotheses of the intrinsic stress flow follow from the geometric law -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
variable {L : ℝ → ℝ} {z v : ℂ}
namespace Uniform
variable (h : Uniform Y L)
include h

/-- Construction of the intrinsic flow. The angular coordinate describing
the closed curve need not be monotone or globally single valued. -/
theorem flow (d : 0<S) : Stress.Flow h.motion S where
  dur := d
  pos t _ := h.pos t
  unit t k := h.unit t k.1 0
  closed t _ := h.cycle t
  pk t _ := h.pk t
  pv t _ := h.pv t
  cx := h.curve.continuous
  cT := h.tangent_cont
  ck := h.bend_smooth.continuous
  cF := h.force_smooth.continuous
  cv := h.tangent_speed.continuous
  cL := h.length.continuous
  cLt := (contDiff_infty_iff_deriv.mp h.length).2.continuous
  ckt := (h.smooth_change h.bend_smooth).continuous
  cspin := h.turn.continuous
  cFss t _ := (Smooth.row (Smooth.space_smooth (Smooth.space_smooth h.force_smooth)) t).continuous
  dx t k s := by rw [h.frame k.1]; exact Smooth.space h.curve t s
  dv t _ := Smooth.space h.tangent_speed t
  df t _ := Smooth.space h.force_smooth t
  df' t _ := Smooth.space (Smooth.space_smooth h.force_smooth) t
  dl t _ := (h.length.differentiable (by simp) t).hasDerivAt
  dT _ i := h.turn_velocity i.1
  dK t _ := h.material h.bend_smooth t
  free _ i := h.free_velocity i.1.le

end Uniform

end

/-! ## Original labels recover every initial geometric field -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
variable (h : Forward γ X)
include h

def chart := (uniform h).motion

theorem chart_flow (d : 0<S) : Stress.Flow (chart h) S := (uniform h).flow d

theorem chart_point (t x : ℝ) : (chart h).γ t (distance X t x)=X t x := curve_distance h t x
theorem chart_start (x : ℝ) : (chart h).γ 0 (distance X 0 x)=γ x := by
  rw [chart_point,h.start]

theorem chart_tangent (x : ℝ) : (chart h).T 0 (distance X 0 x)=Flow.tangent γ x := by
  rw [chart,(uniform h).frame le_rfl,ds,(curve_s h le_rfl _).deriv,label_distance h,h.start]

theorem chart_curvature (x : ℝ) :
    (chart h).K 0 (distance X 0 x)=Flow.curvature γ x := by
  change bend (unitCurve X) 0 (distance X 0 x)=_
  rw [←(uniform h).bend_eq le_rfl,frame_bend h le_rfl,Function.comp_apply,label_distance h,h.start]

theorem chart_image (t : ℝ) : Set.range ((chart h).γ t)=Set.range (X t) := all_labels h t

end

end LengthFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LengthFrame.uniform
#print axioms MigrationGeometry.Carrier.LengthFrame.turn_only
#print axioms MigrationGeometry.Carrier.LengthFrame.Uniform.force_eq
#print axioms MigrationGeometry.Carrier.LengthFrame.Uniform.frenet
#print axioms MigrationGeometry.Carrier.LengthFrame.Uniform.tangent_recovery
#print axioms MigrationGeometry.Carrier.LengthFrame.Uniform.material
#print axioms MigrationGeometry.Carrier.LengthFrame.Uniform.periodic_change
#print axioms MigrationGeometry.Carrier.LengthFrame.Uniform.frame
#print axioms MigrationGeometry.Carrier.LengthFrame.Uniform.pv
#print axioms MigrationGeometry.Carrier.LengthFrame.Uniform.turn_velocity
#print axioms MigrationGeometry.Carrier.LengthFrame.Uniform.free_velocity
#print axioms MigrationGeometry.Carrier.LengthFrame.Uniform.flow
#print axioms MigrationGeometry.Carrier.LengthFrame.chart_flow
#print axioms MigrationGeometry.Carrier.LengthFrame.chart_tangent
#print axioms MigrationGeometry.Carrier.LengthFrame.chart_curvature
