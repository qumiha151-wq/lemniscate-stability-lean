import SolitonClassification.RadialTurnReflection
import SolitonClassification.SupportODE
import SolitonClassification.Ray.ClosedImmersion

/-! # Two central returns close a rotating soliton with exact angle balance -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

/-- A zero of curvature at the similarity center. -/
structure Pin (u : PeriodicSupportProfile a b L) (t : ℝ) : Prop where
  inflection : u.k t = 0
  normal : u.p t = 0
  tangent : u.q t = 0

def reverse (u : PeriodicSupportProfile a b L) (t s : ℝ) : State :=
  ![-u.k (2*t-s),u.v (2*t-s),-u.p (2*t-s),-u.q (2*t-s)]

theorem reverse_d (u : PeriodicSupportProfile a b L) (t s : ℝ) :
    HasDerivAt (reverse u t) (RadialTurns.field a b (reverse u t s)) s := by
  have d := (hasDerivAt_id' s).const_sub (2*t)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [reverse,RadialTurns.field]
  · apply ((u.dk _).neg.comp s d).congr_deriv; ring
  · apply ((u.dv _).comp s d).congr_deriv; ring
  · apply ((u.dp _).neg.comp s d).congr_deriv; ring
  · apply ((u.dq _).neg.comp s d).congr_deriv; ring

theorem Pin.symmetry (p : Pin u t) (s : ℝ) :
    u.k (2*t-s) = -u.k s ∧ u.v (2*t-s) = u.v s ∧
    u.p (2*t-s) = -u.p s ∧ u.q (2*t-s) = -u.q s := by
  have w : reverse u t t = state u t := by
    funext i
    fin_cases i <;> simp [reverse,state,show 2*t-t=t by ring,p.inflection,p.normal,p.tangent]
  have e := congrFun (state_unique (reverse_d u t) (state_deriv u) w) s
  exact ⟨neg_eq_iff_eq_neg.mp (congrFun e 0),congrFun e 1,
    neg_eq_iff_eq_neg.mp (congrFun e 2),neg_eq_iff_eq_neg.mp (congrFun e 3)⟩

theorem Pin.periods (p : Pin u r) (q : Pin u t) :
    Function.Periodic u.k (2*(t-r)) ∧ Function.Periodic u.v (2*(t-r)) ∧
    Function.Periodic u.p (2*(t-r)) ∧ Function.Periodic u.q (2*(t-r)) := by
  have w (s : ℝ) := q.symmetry (2*r-s)
  have e (s : ℝ) : s+2*(t-r) = 2*t-(2*r-s) := by ring
  refine ⟨fun s => ?_,fun s => ?_,fun s => ?_,fun s => ?_⟩
  · rw [e,(w s).1,(p.symmetry s).1,neg_neg]
  · rw [e,(w s).2.1,(p.symmetry s).2.1]
  · rw [e,(w s).2.2.1,(p.symmetry s).2.2.1,neg_neg]
  · rw [e,(w s).2.2.2,(p.symmetry s).2.2.2,neg_neg]

def close (p : Pin u 0) (q : Pin u t) : PeriodicSupportProfile a b (2*t) :=
  let d := show Function.Periodic u.k (2*t) ∧ Function.Periodic u.v (2*t) ∧
      Function.Periodic u.p (2*t) ∧ Function.Periodic u.q (2*t) by simpa using p.periods q
  ⟨u.k,u.v,u.p,u.q,u.dk,u.dv,u.dp,u.dq,d.1,d.2.1,d.2.2.1,d.2.2.2⟩

end

/-! ## Exact real angles and the center of a traversed arc -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {x : PeriodicSupportProfile a b 0}

def angle (u : PeriodicSupportProfile a b L) (s : ℝ) := ∫ r in (0:ℝ)..s, u.k r

theorem angle_d (u : PeriodicSupportProfile a b L) (s : ℝ) :
    HasDerivAt (angle u) (u.k s) s := by
  have c : Continuous u.k := continuous_iff_continuousAt.mpr fun t => (u.dk t).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

@[simp] theorem angle_zero (u : PeriodicSupportProfile a b L) : angle u 0=0 := by simp [angle]

theorem Pin.even_angle (z : Pin u t) (s : ℝ) : angle u (2*t-s) = angle u s := by
  let g := fun r => angle u (2*t-r) - angle u r
  have d (r : ℝ) : HasDerivAt g 0 r := by
    apply (((angle_d u _).comp r ((hasDerivAt_id' r).const_sub (2*t))).sub
      (angle_d u r)).congr_deriv
    rw [(z.symmetry r).1]
    ring
  have h := is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt)
    (fun r => (d r).deriv) s t
  simpa only [g,show 2*t-t=t by ring,sub_self,sub_eq_zero] using h

theorem Pin.angle_period (z : Pin u 0) (y : Pin u t) : Function.Periodic (angle u) (2*t) := by
  intro s
  rw [show s+2*t=2*t-(2*0-s) by ring,y.even_angle,z.even_angle]

/-- The turning vanishes over one complete traversal, without passing to angles modulo 2π. -/
theorem Pin.balance (y : Pin u t) : (∫ s in (0:ℝ)..(2*t), u.k s) = 0 := by
  simpa [angle] using y.even_angle 0

def point (u : PeriodicSupportProfile a b L) (s : ℝ) :=
  (profileX u.p u.q (angle u) s,profileY u.p u.q (angle u) s)

theorem origin_iff (u : PeriodicSupportProfile a b L) (s : ℝ) :
    point u s = 0 ↔ u.p s = 0 ∧ u.q s = 0 := by
  simp only [point,profileX,profileY,Prod.mk_eq_zero]
  constructor
  · rintro ⟨h,k⟩
    have e := cos_sq_add_sin_sq (angle u s)
    constructor
    · linear_combination -sin (angle u s)*h + cos (angle u s)*k - u.p s*e
    · linear_combination cos (angle u s)*h + sin (angle u s)*k - u.q s*e
  · rintro ⟨p,q⟩
    simp [p,q]

theorem Pin.origin (h : Pin u t) : point u t = 0 :=
  (origin_iff _ _).mpr ⟨h.normal,h.tangent⟩

theorem Pin.central (z : Pin u t) (s : ℝ) : point u (2*t-s) = -point u s := by
  obtain ⟨_,_,p,q⟩ := z.symmetry s
  ext <;> simp [point,profileX,profileY,p,q,z.even_angle] <;> ring

end

/-! ## From the two central inflections to a closed unit speed soliton -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {x : PeriodicSupportProfile a b 0}

/-- A segment between two central inflections of a solution on the whole line. -/
structure Half (x : PeriodicSupportProfile a b 0) (t : ℝ) : Prop where
  start : Pin x 0
  finish : Pin x t
  length_pos : 0 < t

namespace Half
variable (p : Half x t)

def curve : ClosedUnitFrenetCurve where
  period := 2*t
  period_pos := mul_pos (by norm_num) p.length_pos
  x := profileX x.p x.q (angle x)
  y := profileY x.p x.q (angle x)
  tx s := cos (angle x s)
  ty s := sin (angle x s)
  k := x.k
  v := x.v
  w s := -x.k s ^ 3 / 2 - a * x.p s - b * x.q s
  dx s := profileX_hasDerivAt _ _ _ _ s (x.dp s) (x.dq s) (angle_d x s)
  dy s := profileY_hasDerivAt _ _ _ _ s (x.dp s) (x.dq s) (angle_d x s)
  dtx s := by apply (angle_d x s).cos.congr_deriv; ring
  dty s := by apply (angle_d x s).sin.congr_deriv; ring
  dk := x.dk
  dv := x.dv
  continuous_w := by
    have e : Continuous x.k := continuous_iff_continuousAt.mpr fun s => (x.dk s).continuousAt
    have i : Continuous x.p := continuous_iff_continuousAt.mpr fun s => (x.dp s).continuousAt
    have j : Continuous x.q := continuous_iff_continuousAt.mpr fun s => (x.dq s).continuousAt
    fun_prop
  unit s := cos_sq_add_sin_sq _
  periodic_x s := by
    unfold profileX
    let j := close p.start p.finish
    rw [p.start.angle_period p.finish,show x.p (s+2*t)=x.p s from j.periodic_p s,
      show x.q (s+2*t)=x.q s from j.periodic_q s]
  periodic_y s := by
    unfold profileY
    let j := close p.start p.finish
    rw [p.start.angle_period p.finish,show x.p (s+2*t)=x.p s from j.periodic_p s,
      show x.q (s+2*t)=x.q s from j.periodic_q s]
  periodic_tx s := by simp only [p.start.angle_period p.finish s]
  periodic_ty s := by simp only [p.start.angle_period p.finish s]
  periodic_k := (close p.start p.finish).periodic_k
  periodic_v := (close p.start p.finish).periodic_v

theorem supports (s : ℝ) :
    p.curve.normalSupport s = x.p s ∧ p.curve.tangentSupport s = x.q s := by
  have h := cos_sq_add_sin_sq (angle x s)
  simp only [ClosedUnitFrenetCurve.normalSupport,ClosedUnitFrenetCurve.tangentSupport,curve,
    profileX,profileY]
  constructor
  · linear_combination x.p s*h
  · linear_combination x.q s*h

theorem law (s : ℝ) : p.curve.positionForce s =
    -a*p.curve.normalSupport s-b*p.curve.tangentSupport s := by
  rw [p.curve.positionForce_eq,(p.supports s).1,(p.supports s).2]
  simp only [ClosedUnitFrenetCurve.force,curve]
  ring

theorem turning : (∫ s in (0:ℝ)..p.curve.period, p.curve.k s) = 0 := p.finish.balance

theorem centered (s : ℝ) : (p.curve.x (-s),p.curve.y (-s)) =
    -(p.curve.x s,p.curve.y s) := by
  change point x (-s) = -point x s
  simpa using p.start.central s

end Half

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Pin.symmetry
#print axioms ClosedSimilarity.Limits.Spiral.Pin.periods
#print axioms ClosedSimilarity.Limits.Spiral.close
#print axioms ClosedSimilarity.Limits.Spiral.Pin.even_angle
#print axioms ClosedSimilarity.Limits.Spiral.Pin.angle_period
#print axioms ClosedSimilarity.Limits.Spiral.Pin.balance
#print axioms ClosedSimilarity.Limits.Spiral.origin_iff
#print axioms ClosedSimilarity.Limits.Spiral.Pin.central
#print axioms ClosedSimilarity.Limits.Spiral.Half.curve
#print axioms ClosedSimilarity.Limits.Spiral.Half.law
#print axioms ClosedSimilarity.Limits.Spiral.Half.turning
#print axioms ClosedSimilarity.Limits.Spiral.Half.centered
