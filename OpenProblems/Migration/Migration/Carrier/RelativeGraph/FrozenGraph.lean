import Migration.Carrier.RelativeGraph.TransportedHeight
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Exact reference graphs and their derivatives along moving observations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace RelativeGraph

section
open Stress WaveFlow
variable {S t x y a b : ℝ} {V P G H : ℝ → ℝ → ℝ}

theorem horizontal_param (c : Joint G) (d : Joint H)
    (r : ∀ t x, HasDerivAt (G t) (H t x) x) (x a b : ℝ) :
    HasDerivAt (fun y => ∫ u in a..b, G u y) (∫ u in a..b, H u x) x := by
  let A (y : ℝ) := y+(x-1)
  have k : Continuous (fun z : ℝ × ℝ => (z.2,A z.1)) :=
    continuous_snd.prodMk (continuous_fst.add continuous_const)
  have e := param (f:=fun y u => G u (A y)) (df:=fun y u => H u (A y))
    (by norm_num : (1:ℝ)∈Ioo 0 2) (c.comp k) (d.comp k)
    (fun y _ u => HasDerivAt.comp_add_const y (x-1) (r u (A y))) a b
  have j := HasDerivAt.comp_add_const x (1-x) (f:=fun y => ∫ u in a..b, G u (A y))
    (f':=∫ u in a..b, H u x) (by
      rw [show x+(1-x)=1 by ring]
      simpa only [show A 1=x by unfold A; ring] using e)
  simpa only [show ∀ z, A (z+(1-x))=z from fun _ => by unfold A; ring] using j

/-- Recover the time evolution of a slope from its height equation.
Only spatial differentiability of the prescribed velocity is needed. -/
theorem slope_time (ht : 0<t) (c : Joint G) (d : Joint H)
    (r : ∀ t x, HasDerivAt (G t) (H t x) x)
    (p : ∀ t x, HasDerivAt (V t) (P t x) x)
    (l : ∀ t, 0<t → ∀ x, HasDerivAt (fun u => V u x) (G t x) t) (x : ℝ) :
    HasDerivAt (fun u => P u x) (H t x) t := by
  have j : Continuous (fun u => H u x) := d.comp (continuous_id.prodMk continuous_const)
  apply ((intervalIntegral.integral_hasDerivAt_right (a:=t) (b:=t)
    (j.intervalIntegrable ..) (j.stronglyMeasurableAtFilter _ _) j.continuousAt).add_const
    (P t x)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with u hu
  have w : (fun y => ∫ v in t..u, G v y) = fun y => V u y-V t y := by
    funext y
    have k : Continuous (fun z => G z y) := c.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z a => l z (lt_of_lt_of_le (lt_min ht hu) a.1) y) (k.intervalIntegrable ..)
  have q := horizontal_param c d r x t u
  rw [w] at q
  exact sub_eq_iff_eq_add.mp (((p u x).sub (p t x)).unique q)

end

/-! ## Differentiating the reference field at a moving abscissa -/

section
open Stress WaveFlow
variable {S t x y a b : ℝ} {V P G H : ℝ → ℝ → ℝ}
open ContinuousLinearMap

theorem path_rule (ht : 0<t) (c : Joint G) (d : Joint P)
    (p : ∀ t x, HasDerivAt (V t) (P t x) x)
    (l : ∀ t, 0<t → ∀ x, HasDerivAt (fun u => V u x) (G t x) t)
    {f : ℝ → ℝ} (e : HasDerivAt f y t) :
    HasDerivAt (fun u => V u (f u)) (G t (f t)+P t (f t)*y) t := by
  have j : Continuous (fun x : ℝ => toSpanSingleton ℝ x) := by
    have k : ContDiff ℝ 0 (fun x : ℝ => toSpanSingleton ℝ x) :=
      (contDiff_const (c:=ContinuousLinearMap.id ℝ ℝ)).smulRight contDiff_id
    exact k.continuous
  have h : HasFDerivAt (Function.uncurry V)
      ((toSpanSingleton ℝ (G t (f t))).coprod (toSpanSingleton ℝ (P t (f t)))) (t,f t) := by
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (u:=(t,f t)) (f:=V)
      (f₁:=fun u x => toSpanSingleton ℝ (G u x)) (f₂:=fun u x => toSpanSingleton ℝ (P u x))
    · filter_upwards [continuousAt_fst.eventually (eventually_gt_nhds ht)] with z hz
      exact (l _ hz _).hasFDerivAt
    · exact Eventually.of_forall fun z => (p _ _).hasFDerivAt
    · exact (j.comp c).continuousAt
    exact (j.comp d).continuousAt
  apply (h.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk e)).congr_deriv
  simp [mul_comm]

end

/-! ## A general reference graph without periodicity or a prescribed origin -/

section
open Stress WaveFlow
variable {S t x y a b : ℝ} {V P G H : ℝ → ℝ → ℝ}

def spatial (V : ℝ → ℝ → ℝ) (j : ℕ) (t : ℝ) := iteratedDeriv j (V t)
def speed (V : ℝ → ℝ → ℝ) (t x : ℝ) :=
  Graph.speed (spatial V 1 t x) (spatial V 2 t x) (spatial V 3 t x) (spatial V 4 t x)
def speedX (V : ℝ → ℝ → ℝ) (t : ℝ) := deriv (speed V t)

/-- The reference may be translated or rescaled in the horizontal parameter.
The evolution law is required only for strictly positive times. -/
structure Trial (V : ℝ → ℝ → ℝ) : Prop where
  joint : ∀ j, Joint (spatial V j)
  dx : ∀ j t x, HasDerivAt (spatial V j t) (spatial V (j+1) t x) x
  law : ∀ t, 0<t → ∀ x, HasDerivAt (fun u => V u x) (speed V t x) t

theorem of_periodic (g : Graph.Motion a V) : Trial V := ⟨g.joint,g.spatial,g.law⟩

namespace Trial
variable (g : Trial V)
include g

theorem height : Joint V := by
  simpa only [Joint,spatial,iteratedDeriv_zero] using g.joint 0

theorem slope (t x : ℝ) : HasDerivAt (V t) (spatial V 1 t x) x := by
  simpa only [spatial,iteratedDeriv_zero] using g.dx 0 t x

theorem velocity : Joint (speed V) := by
  have p := g.joint 1
  have q := g.joint 2
  have r := g.joint 3
  have z := g.joint 4
  unfold Joint at *
  unfold speed Graph.speed
  fun_prop (disch:=intros; positivity)

end Trial

end

/-! ## Joint continuity of the spatial derivative of the velocity -/

section
open Stress WaveFlow
variable {S t x y a b : ℝ} {V P G H : ℝ → ℝ → ℝ}
namespace Trial
variable (g : Trial V)
include g

theorem speed_derivative :
    Joint (speedX V) ∧ ∀ t x, HasDerivAt (speed V t) (speedX V t x) x := by
  have h (t x : ℝ) := by
    have p := g.dx 1 t x
    have q := g.dx 2 t x
    have r := g.dx 3 t x
    have z := g.dx 4 t x
    have i := (p.pow 2).const_add 1
    exact ((z.neg.div (i.pow 2) (by simp only [Pi.pow_apply]; positivity)).add
      ((((p.const_mul 10).mul q).mul r).div (i.pow 3) (by simp only [Pi.pow_apply]; positivity))).add
      ((((p.pow 2).const_mul 15).const_sub (5/2) |>.mul (q.pow 3)).div (i.pow 4) (by simp only [Pi.pow_apply]; positivity))
  refine ⟨?_,fun t x => (h t x).differentiableAt.hasDerivAt⟩
  rw [show speedX V = _ from funext fun t => funext fun x => (h t x).deriv]
  have p := g.joint 1
  have q := g.joint 2
  have r := g.joint 3
  have z := g.joint 4
  have u := g.joint 5
  unfold Joint at *
  norm_num only [Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Nat.reduceAdd]
  fun_prop (disch:=intros; positivity)

end Trial

end

/-! ## Material derivative of each of the first two reference fields -/

section
open Stress WaveFlow
variable {S t x y a b : ℝ} {V P G H : ℝ → ℝ → ℝ}
namespace Trial
variable (g : Trial V)
include g

theorem time_slope (t : ℝ) (ht : 0<t) (x : ℝ) :
    HasDerivAt (fun u => spatial V 1 u x) (speedX V t x) t :=
  slope_time ht g.velocity g.speed_derivative.1 g.speed_derivative.2 g.slope g.law x

theorem path (ht : 0<t) {f : ℝ → ℝ} (e : HasDerivAt f y t) :
    HasDerivAt (fun u => V u (f u)) (speed V t (f t)+spatial V 1 t (f t)*y) t :=
  path_rule ht g.velocity (g.joint 1) g.slope g.law e

theorem tangent_path (ht : 0<t) {f : ℝ → ℝ} (e : HasDerivAt f y t) :
    HasDerivAt (fun u => spatial V 1 u (f u))
      (speedX V t (f t)+spatial V 2 t (f t)*y) t :=
  path_rule ht g.speed_derivative.1 (g.joint 2) (g.dx 1) g.time_slope e

end Trial

end

/-! ## A reflected and rescaled graph with the phase fixed at its center -/

section
open Stress WaveFlow
variable {S t x y a b : ℝ} {V P G H : ℝ → ℝ → ℝ}
variable {c z : ℝ}

/-- An exact solution with horizontal phase a at x=c, scale b and
vertical offset z. These constants are frozen over the whole plane. -/
def freeze (V : ℝ → ℝ → ℝ) (b a c z t x : ℝ) :=
  z+b*V (t/b^4) (a-(x-c)/b)

theorem phase_derivative (b a c x : ℝ) :
    HasDerivAt (fun y => a-(y-c)/b) (-1/b) x := by
  simpa only [neg_div] using (((hasDerivAt_id' x).sub_const c).div_const b).const_sub a

namespace Trial
variable (g : Trial V)
include g

theorem spatial_freeze (b a c z : ℝ) (j : ℕ) (t x : ℝ) :
    spatial (freeze V b a c z) (j+1) t x =
      b*(-1/b)^(j+1)*spatial V (j+1) (t/b^4) (a-(x-c)/b) := by
  induction j generalizing x with
  | zero =>
    have h := (((g.slope (t/b^4) _).comp x (phase_derivative b a c x)).const_mul b).const_add z
    rw [spatial,iteratedDeriv_one]
    apply h.deriv.trans
    ring
  | succ j ih =>
    have e : spatial (freeze V b a c z) (j+1) t =
        fun x => b*(-1/b)^(j+1)*spatial V (j+1) (t/b^4) (a-(x-c)/b) := funext ih
    change iteratedDeriv (j+1+1) (freeze V b a c z t) x = _
    rw [iteratedDeriv_succ]
    unfold spatial at e
    rw [e]
    have h := ((g.dx (j+1) (t/b^4) _).comp x (phase_derivative b a c x)).const_mul (b*(-1/b)^(j+1))
    apply h.deriv.trans
    ring

end Trial

end

/-! ## The frozen graph obeys the same elastic law -/

section
open Stress WaveFlow
variable {S t x y a b : ℝ} {V P G H : ℝ → ℝ → ℝ}
variable {c z : ℝ}

theorem speed_scale (h : b≠0) (p q r u : ℝ) :
    Graph.speed (b*(-1/b)^1*p) (b*(-1/b)^2*q) (b*(-1/b)^3*r) (b*(-1/b)^4*u) =
      b*(Graph.speed p q r u * (1/b^4)) := by
  rw [show b*(-1/b)^1 = -1 by field_simp]
  simp only [neg_one_mul,Graph.speed,neg_sq]
  field_simp

namespace Trial
variable (g : Trial V)
include g

theorem rescale (h : b≠0) (a c z : ℝ) : Trial (freeze V b a c z) where
  joint j := by
    have e : Continuous (fun y : ℝ × ℝ => (y.1/b^4,a-(y.2-c)/b)) := by fun_prop
    rcases j with _|j
    · simp only [Joint,spatial,iteratedDeriv_zero,freeze]
      exact continuous_const.add (continuous_const.mul (g.height.comp e))
    simp only [Joint,g.spatial_freeze]
    exact continuous_const.mul ((g.joint (j+1)).comp e)
  dx j t x := by
    have l : DifferentiableAt ℝ (spatial (freeze V b a c z) j t) x := by
      rcases j with _|j
      · simp only [spatial,iteratedDeriv_zero]
        exact ((((g.slope (t/b^4) _).comp x (phase_derivative b a c x)).const_mul b).const_add
          z).differentiableAt
      rw [show spatial (freeze V b a c z) (j+1) t = _ from funext (g.spatial_freeze b a c z j t)]
      exact (((g.dx (j+1) (t/b^4) _).comp x (phase_derivative b a c x)).const_mul
        (b*(-1/b)^(j+1))).differentiableAt
    unfold spatial
    rw [iteratedDeriv_succ]
    exact l.hasDerivAt
  law t ht x := by
    have k := g.law (t/b^4) (div_pos ht (by positivity)) (a-(x-c)/b)
    apply (((k.comp t ((hasDerivAt_id' t).div_const (b^4))).const_mul b).const_add z).congr_deriv
    unfold speed
    rw [g.spatial_freeze b a c z 0,g.spatial_freeze b a c z 1,
      g.spatial_freeze b a c z 2,g.spatial_freeze b a c z 3]
    exact (speed_scale h _ _ _ _).symm

end Trial

end

/-! ## The stationary reference in a region with no oscillation -/

section
open Stress WaveFlow
variable {S t x y a b : ℝ} {V P G H : ℝ → ℝ → ℝ}
variable {c z : ℝ}

theorem level_jet (z : ℝ) (j : ℕ) (t : ℝ) :
    spatial (fun _ _ => z) (j+1) t = 0 := by
  induction j with
  | zero => simp [spatial,iteratedDeriv_one,deriv_const']; rfl
  | succ j ih =>
    unfold spatial at *
    rw [iteratedDeriv_succ,ih,deriv_zero]

theorem level (z : ℝ) : Trial (fun _ _ => z) where
  joint j := by
    rcases j with _|j
    · simp [Joint,spatial,iteratedDeriv_zero]; exact continuous_const
    simp [Joint,level_jet]; exact continuous_const
  dx j t x := by
    rcases j with _|j
    · rw [level_jet z 0,spatial,iteratedDeriv_zero]
      exact hasDerivAt_const x z
    rw [level_jet,level_jet]
    exact hasDerivAt_const x 0
  law t _ x := by
    unfold speed
    rw [level_jet z 0,level_jet z 1,level_jet z 2,level_jet z 3]
    simpa [Graph.speed] using hasDerivAt_const t z

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.slope_time
#print axioms MigrationGeometry.Carrier.RelativeGraph.path_rule
#print axioms MigrationGeometry.Carrier.RelativeGraph.of_periodic
#print axioms MigrationGeometry.Carrier.RelativeGraph.Trial.velocity
#print axioms MigrationGeometry.Carrier.RelativeGraph.Trial.speed_derivative
#print axioms MigrationGeometry.Carrier.RelativeGraph.Trial.tangent_path
#print axioms MigrationGeometry.Carrier.RelativeGraph.Trial.spatial_freeze
#print axioms MigrationGeometry.Carrier.RelativeGraph.Trial.rescale
#print axioms MigrationGeometry.Carrier.RelativeGraph.level
