import LengthGrowth.LongChords.PhaseDensity
import LengthGrowth.ActualFlow.MixedPartials

/-! # Curvature has no zeros and phase derivatives commute -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

structure Shape where
  L : ℝ
  lp : 0<L
  x : ℝ → ℝ
  y : ℝ → ℝ
  U : ℝ → ℝ
  V : ℝ → ℝ
  κ : ℝ → ℝ
  px : Function.Periodic x L
  py : Function.Periodic y L
  pu : Function.Periodic U L
  pv : Function.Periodic V L
  dx : ∀ s, HasDerivAt x (U s) s
  dy : ∀ s, HasDerivAt y (V s) s
  du : ∀ s, HasDerivAt U (-κ s*V s) s
  dv : ∀ s, HasDerivAt V (κ s*U s) s
  unit : ∀ s,U s^2+V s^2=1

namespace Shape
variable (Y : Shape)

def h (s : ℝ) := -Y.x s*Y.V s+Y.y s*Y.U s
def g (s : ℝ) := Y.x s*Y.U s+Y.y s*Y.V s
def support (a b s : ℝ) := a*Y.h s+b*Y.g s
def along (a b s : ℝ) := a*Y.g s-b*Y.h s
def Normal (a b : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ s,Y.κ s*F s+Y.support a b s=0

theorem dh (s : ℝ) : HasDerivAt Y.h (-Y.κ s*Y.g s) s := by
  apply ((((Y.dx s).neg).mul (Y.dv s)).add ((Y.dy s).mul (Y.du s))).congr_deriv
  simp only [g,Pi.neg_apply];ring

theorem dg (s : ℝ) : HasDerivAt Y.g (1+Y.κ s*Y.h s) s := by
  apply (((Y.dx s).mul (Y.du s)).add ((Y.dy s).mul (Y.dv s))).congr_deriv
  unfold h;linear_combination Y.unit s

theorem support_per (a b : ℝ) : Function.Periodic (Y.support a b) Y.L :=
  fun s => by simp only [support,h,g,Y.px s,Y.py s,Y.pu s,Y.pv s]

theorem along_cont (a b : ℝ) : Continuous (Y.along a b) :=
  continuous_iff_continuousAt.mpr fun s => (((Y.dg s).const_mul a).sub
    ((Y.dh s).const_mul b)).continuousAt

theorem dsupport (a b s : ℝ) :
    HasDerivAt (Y.support a b) (b-Y.κ s*Y.along a b s) s := by
  apply (((Y.dh s).const_mul a).add ((Y.dg s).const_mul b)).congr_deriv
  unfold along;ring

theorem bent : ∃ x,Y.κ x ≠ 0 := by
  by_contra! u
  have cv (s) : Y.V s=Y.V 0 := is_const_of_deriv_eq_zero
    (fun i => (Y.dv i).differentiableAt)
    (fun i => by rw [(Y.dv i).deriv,u,zero_mul]) _ _
  have cu (s) : Y.U s=Y.U 0 := is_const_of_deriv_eq_zero
    (fun i => (Y.du i).differentiableAt)
    (fun i => by rw [(Y.du i).deriv,u,neg_zero,zero_mul]) _ _
  obtain ⟨s,_,z⟩ := exists_hasDerivAt_eq_zero Y.lp
    (show Continuous Y.x from continuous_iff_continuousAt.mpr (fun s => (Y.dx s).continuousAt)).continuousOn
    (by simpa only [zero_add] using (Y.px 0).symm) (fun s _ => Y.dx s)
  obtain ⟨t,_,w⟩ := exists_hasDerivAt_eq_zero Y.lp
    (show Continuous Y.y from continuous_iff_continuousAt.mpr (fun s => (Y.dy s).continuousAt)).continuousOn
    (by simpa only [zero_add] using (Y.py 0).symm) (fun s _ => Y.dy s)
  have h := Y.unit 0
  rw [cu] at z
  rw [cv] at w
  norm_num [z,w] at h
end Shape
end Similarity

end

/-! ## A single integrating factor covers zero and nonzero rotation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

namespace Shape
variable {Y : Shape} {F : ℝ → ℝ}
theorem Normal.curved (h : Y.Normal a b F) (p : ∀ s, 0<F s) (c : Continuous F) :
    ∀ s, Y.κ s≠0 := by
  intro s hs
  let R (x : ℝ) := Y.along a b x/F x
  have cr : Continuous R := (Y.along_cont a b).div c (fun x => (p x).ne')
  let W (x : ℝ) := exp (-(∫ u in s..x,R u))
  have d (x) : HasDerivAt W (W x*(-R x)) x :=
    (intervalIntegral.integral_hasDerivAt_right (cr.intervalIntegrable s x)
      cr.aestronglyMeasurable.stronglyMeasurableAtFilter cr.continuousAt).neg.exp
  let Z (x) := W x*Y.support a b x
  have dz (x) : HasDerivAt Z (b*W x) x := by
    apply ((d x).mul (Y.dsupport a b x)).congr_deriv
    unfold R
    have := p x
    field_simp
    linear_combination -W x*Y.along a b x*h x
  have z : Y.support a b s=0 := by simpa only [hs,zero_mul,zero_add] using h s
  have eq : Z s=Z (s+Y.L) := by simp only [Z,Y.support_per a b s,z,mul_zero]
  obtain ⟨x,_,q⟩ := exists_hasDerivAt_eq_zero (lt_add_of_pos_right s Y.lp)
    (show Continuous Z from continuous_iff_continuousAt.mpr (fun x => (dz x).continuousAt)).continuousOn
    eq (fun x _ => dz x)
  have zero : b=0 := (mul_eq_zero.mp q).resolve_right (exp_pos _).ne'
  obtain ⟨y,k⟩ := Y.bent
  have e := is_const_of_deriv_eq_zero (f:=Z) (fun i => (dz i).differentiableAt)
    (fun i => by rw [(dz i).deriv,zero,zero_mul]) y s
  have i : Y.support a b y=0 :=
    (mul_eq_zero.mp (show W y*Y.support a b y=0 from e.trans (by rw [show Z s=W s*Y.support a b s from rfl,z,mul_zero]))).resolve_left (exp_pos _).ne'
  exact (mul_ne_zero k (p y).ne') (by simpa only [i,add_zero] using h y)
end Shape
end Similarity

end

/-! ## Time and space derivatives of the inverse phase coordinate -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

namespace Coordinate
variable {q : ℝ × ℝ → ℝ}
def den (q : ℝ × ℝ → ℝ) (t s : ℝ) := partialSpace q (t,s)
def speed (q : ℝ × ℝ → ℝ) (t s : ℝ) := partialTime q (t,s)

theorem dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (h : DifferentiableAt ℝ f (t,s)) :
    HasDerivAt (fun x => f (t,x)) (partialSpace f (t,s)) s :=
  h.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))

theorem dt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (h : DifferentiableAt ℝ f (t,s)) :
    HasDerivAt (fun x => f (x,s)) (partialTime f (t,s)) t :=
  h.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))

theorem along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {b : ℝ → ℝ} (p : DifferentiableAt ℝ f (t,b t))
    (d : HasDerivAt b v t) :
    HasDerivAt (fun x => f (x,b x)) (partialTime f (t,b t)+v • partialSpace f (t,b t)) t := by
  apply (p.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk d)).congr_deriv
  unfold partialTime partialSpace
  rw [←map_smul,←map_add]
  simp

theorem pq (h : ContDiffAt ℝ 2 q (t,s)) : DifferentiableAt ℝ (partialSpace q) (t,s) :=
  ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

theorem pt (h : ContDiffAt ℝ 2 q (t,s)) : DifferentiableAt ℝ (partialTime q) (t,s) :=
  ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

theorem mixed (h : ContDiffAt ℝ 2 q (t,s)) :
    HasDerivAt (fun u => den q u s) (deriv (speed q t) s) t := by
  have d := dt (pq h)
  have e : deriv (speed q t) s=partialSpace (partialTime q) (t,s) := (dx (pt h)).deriv
  rw [e,←actual_partials_commute h]
  exact d

theorem period (h : ∀ x,ContDiffAt ℝ 2 q (t,x))
    (z : ∀ x, q (t,x+r)=q (t,x)+a) : Function.Periodic (den q t) r := by
  intro s
  have u := dx ((h (s+r)).differentiableAt (by norm_num))
  have v := dx ((h s).differentiableAt (by norm_num))
  exact (u.comp_add_const s r).unique
    ((v.add_const a).congr_of_eventuallyEq (Eventually.of_forall z))

theorem mass (h : ∀ x,ContDiffAt ℝ 2 q (t,x))
    (z : ∀ x, q (t,x+r)=q (t,x)+a) : (∫ x in 0..r,den q t x) = a := by
  have d (s) : HasDerivAt (fun x => q (t,x)) (den q t s) s :=
    dx ((h s).differentiableAt (by norm_num))
  have j : Continuous (den q t) :=
    continuous_iff_continuousAt.mpr fun s => (dx (pq (h s))).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (j.intervalIntegrable _ _)]
  simpa only [zero_add,add_sub_cancel_left] using congrArg (fun y => y-q (t,0)) (z 0)

end Coordinate
end Similarity

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Similarity.Shape.bent
#print axioms LengthGrowth.LongChords.Similarity.Shape.Normal.curved
#print axioms LengthGrowth.LongChords.Similarity.Coordinate.mixed
#print axioms LengthGrowth.LongChords.Similarity.Coordinate.mass
