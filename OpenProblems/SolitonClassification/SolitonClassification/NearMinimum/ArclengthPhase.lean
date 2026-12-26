import SolitonClassification.NearMinimum.PhaseMeeting

/-! # The signed physical phase is the arclength lift in both orientations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Radial (run site)
open Excess.Winding (clock)
variable {u' r' : ℝ}
variable {d T : ℝ}

/-- A jet at a slow parameter, viewed at a positive arclength scale d
and with one of the two orientations. -/
structure Reading (p : Profile) (e d s : ℝ) (v : Vector4) : Prop where
  sign : e^2=1
  scale : 0<d
  value : v=rescale (e*d) (jet p (p.arcAt s))

namespace Reading
variable (h : Reading p e d s v)
include h

theorem k : v 0=e*d*p.A*p.slow.K s := by
  change _=e*d*p.A*(p.c.k (p.arcAt s)/p.A)
  rw [mul_assoc _ p.A,mul_div_cancel₀ _ p.Ap.ne',h.value];rfl

theorem j : v 1=(d*p.A)^2*p.slow.J s := by
  change _=(d*p.A)^2*(p.c.v (p.arcAt s)/p.A^2)
  rw [mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ p.Ap.ne'),h.value]
  change (e*d)^2*_=_
  rw [mul_pow,h.sign,one_mul];rfl

theorem f : v 2= -(e*d^3*p.A*p.slow.F s) := by
  change _= -(e*d^3*p.A*(p.c.force (p.arcAt s)/p.A))
  rw [mul_assoc _ p.A,mul_div_cancel₀ _ p.Ap.ne',h.value]
  change (e*d)^3*(-p.orbit.F _)=_
  rw [mul_pow,pow_succ e,h.sign,one_mul,p.orbit_force]
  ring

theorem mag : Frame.mag v=(d*p.A)^2*p.slow.w s := by
  apply (sq_eq_sq₀ (Frame.mag0 _) (mul_nonneg (sq_nonneg _) (p.slow.w_nn _))).mp
  rw [Frame.mag_sq,h.k,h.j,mul_pow _ (p.slow.w _),p.slow.w_sq,
    mul_pow (e*d*p.A),mul_pow (e*d),mul_pow e,h.sign]
  ring

theorem root : Frame.root v*√2=d*p.A*p.slow.r s := by
  have a := h.scale
  have b := p.Ap
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_pos a b).le (Real.sqrt_nonneg _))).mp
  change (Frame.root v*√2)^2=(d*p.A*p.slow.r s)^2
  rw [mul_pow,Frame.root_sq,h.mag,Real.sq_sqrt (by norm_num),mul_pow _ (p.slow.r _),p.slow.r_sq]
  ring

theorem pos (i : 0<p.slow.w s) : 0<Frame.mag v := by
  rw [h.mag]
  exact mul_pos (sq_pos_of_pos (mul_pos h.scale p.Ap)) i

theorem stress (i : 0<p.slow.w s) : Frame.shape v=e*√2*p.slow.m s := by
  have a := Frame.positive (h.pos i)
  have c := p.slow.r_pos i
  rw [Frame.shape,h.k,Motion.m]
  field_simp
  linear_combination -e*p.slow.K s*h.root

theorem slope : Frame.slope v=p.slow.v s := by
  rw [Frame.slope,h.mag,h.j,mul_div_mul_left _ _ (pow_ne_zero _ (mul_pos h.scale p.Ap).ne')]
  rfl

end Reading
end Cubic

end

/-! ## The exact angular velocity and the slow coordinate of the physical launch -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Radial (run site)
open Excess.Winding (clock)
variable {u' r' : ℝ}
variable {d T : ℝ}

theorem Reading.rate (h : Reading p e d s v) (i : 0<p.slow.w s) :
    velocity v=d/p.A*p.slow.clock s := by
  have a := h.scale
  have b := p.Ap
  have r := Frame.positive (h.pos i)
  have y : Frame.root v/√2=d*p.A*p.slow.r s/2 := by
    rw [←h.root]
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have j : velocity v=Frame.root v/√2+Frame.shape v*v 2/(2*Frame.mag v*√2) := by
    rw [velocity,factor,←Frame.root_sq]
    field_simp
  rw [j,y,h.stress i,h.f,h.mag,Motion.clock]
  change _=d/p.A*(p.A^2*p.slow.r s/2-_)
  field_simp
  linear_combination -p.slow.m s*p.slow.F s*h.sign

/-- Conversion from inner arclength to outward slow time. -/
def tick (p : Profile) (r u x : ℝ) := u+shrink r/(D*p.A)*x

theorem tick_span (p : Profile) (i : 0≤r) (u t : ℝ) :
    tick p r u (span p r u t)=t := by
  have d := mul_pos D_pos p.Ap
  rw [tick,span,←mul_div_assoc,←mul_assoc,div_mul_cancel₀ _ d.ne',mul_div_cancel_left₀ _ (Radial.shrink_pos i).ne']
  ring

theorem span_tick (p : Profile) (i : 0≤r) (u x : ℝ) :
    span p r u (tick p r u x)=x := by
  rw [span,tick,add_sub_cancel_left,←mul_assoc,mul_div_cancel₀ _ (mul_pos D_pos p.Ap).ne',
    mul_div_cancel_left₀ _ (Radial.shrink_pos i).ne']

theorem tick_inc (p : Profile) (i : 0≤r) (u : ℝ) : StrictMono (tick p r u) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h
    (div_pos (Radial.shrink_pos i) (mul_pos D_pos p.Ap))) _

theorem tick_mem (p : Profile) (i : 0≤r) (m : x∈Icc 0 (span p r u T)) :
    tick p r u x∈Icc u T := by
  have a := tick_inc p i u
  have z : tick p r u 0=u := by simp [tick]
  exact ⟨z.symm.le.trans (a.monotone m.1),(a.monotone m.2).trans_eq (tick_span p i _ _)⟩

theorem Placed.reading (a : Placed l p y e (run p y e u) R) (x : ℝ) :
    Reading p e (shrink (run p y e u)) (parameter e (tick p (run p y e u) u x)) (l.curve x) := by
  refine ⟨a.sign,Radial.shrink_pos a.length,?_⟩
  rw [a.read,←show clock p e (tick p (run p y e u) u x)=p.arcAt (parameter e (tick p (run p y e u) u x)) from rfl,←jet_site p a.sign,←at_span a.sign p y u _ a.length,span_tick p a.length]

end Cubic

end

/-! ## The positive stress interval and the signed phase lift -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Radial (run site)
open Excess.Winding (clock)
variable {u' r' : ℝ}
variable {d T : ℝ}
variable {F : ℝ → ℝ} {b₀ b₁ : ℝ}

def phase (p : Profile) (e r u σ x : ℝ) :=
  Wave.angle p.slow (parameter e u) e σ (parameter e (tick p r u x))

def first (σ : ℝ) (v : Vector4) := Ray.ovalStart (σ*Frame.shape v/√2)

/-- The lifted phase, before the cube-root change of variable. -/
structure Lift (l : Launch) (σ T : ℝ) (F : ℝ → ℝ) : Prop where
  sign : σ^2=1
  real : 0<l.a
  unit : l.a^2+l.b^2=1
  init : F 0=first σ l.z
  mag : ∀ x∈Icc 0 T, 0<Frame.mag (l.curve x)
  head : ∀ x∈Icc 0 T, Frame.shape (l.curve x)=σ*√2*M (F x)
  tail : ∀ x∈Icc 0 T, Frame.slope (l.curve x)=σ*V (F x)
  derivative : ∀ x∈Icc 0 T, HasDerivAt F (velocity (l.curve x)) x

structure Light (p : Profile) (e u σ T : ℝ) : Prop where
  start : u≤T
  direction : 0≤σ*p.slow.v (parameter e u)
  pos : ∀ y∈Icc u T, 0<p.slow.w (parameter e y)

theorem Light.lit (h : Light p e u σ T) (j : t∈Icc u T) :
    Wave.Lit p.slow (min (parameter e u) (parameter e t)) (max (parameter e u) (parameter e t)) := by
  intro x g
  obtain ⟨z,k,rfl⟩ := (parameter_c e).continuousOn.surjOn_uIcc (left_mem_Icc.mpr h.start) j
    (show x∈uIcc (parameter e u) (parameter e t) from g)
  exact h.pos z k

theorem phase_span (p : Profile) (i : 0≤r) (e u σ t : ℝ) :
    phase p e r u σ (span p r u t)=Radial.clockPhase p e σ u t+crest := by
  rw [phase,tick_span p i,Radial.clockPhase,Wave.phase,sub_add_cancel]

theorem tick_d (p : Profile) (e r u x : ℝ) :
    HasDerivAt (fun x => parameter e (tick p r u x)) (e*shrink r/p.A) x := by
  have a := (((hasDerivAt_id' x).const_mul (shrink r/(D*p.A))).const_add u)
  apply (((a.const_mul D).sub_const halfTime).const_mul e).congr_deriv
  field_simp [D_pos.ne']

end Cubic

end

/-! ## Exact shape and derivative of the physical phase -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Radial (run site)
open Excess.Winding (clock)
variable {u' r' : ℝ}
variable {d T : ℝ}
variable {F : ℝ → ℝ} {b₀ b₁ : ℝ}

theorem Placed.lift (a : Placed l p y e (run p y e u) R) (h : Light p e u σ T) (j : σ^2=1)
    (m : 0<l.a) (w : l.a^2+l.b^2=1) :
    Lift l σ (span p (run p y e u) u T) (phase p e (run p y e u) u σ) := by
  let r := run p y e u
  have g : 0< p.slow.w (parameter e (tick p r u 0)) :=
    h.pos _ (tick_mem p a.length (left_mem_Icc.mpr (span_nonneg p a.length h.start)))
  have b : ∀ x∈Icc 0 (span p r u T), tick p r u x ∈ Icc u T :=
    fun _ i => tick_mem p a.length i
  refine ⟨j,m,w,?_,fun x i => (a.reading x).pos (h.pos _ (b x i)),?_,?_,?_⟩
  · have v := (a.reading 0).stress g
    simp only [Launch.start,tick,mul_zero,add_zero] at v
    simp only [phase,tick,mul_zero,add_zero,Wave.start_eq,first,v]
    congr 1
    field_simp
  · intro x i
    have k := (h.lit (b x i)).lift left_mem_uIcc a.sign j h.direction right_mem_uIcc
    rw [(a.reading x).stress (h.pos _ (b x i)),phase,k.1]
    linear_combination e*√2*p.slow.m (parameter e (tick p r u x))*j.symm
  · intro x i
    have k := (h.lit (b x i)).lift left_mem_uIcc a.sign j h.direction right_mem_uIcc
    rw [(a.reading x).slope,phase,k.2,←mul_assoc,←sq,j,one_mul]
  intro x i
  have k := (h.lit (b x i)).derivative left_mem_uIcc right_mem_uIcc e σ
  apply (k.comp x (tick_d p e r u x)).congr_deriv
  rw [(a.reading x).rate (h.pos _ (b x i))]
  linear_combination p.slow.clock (parameter e (tick p r u x))*shrink r/p.A*a.sign

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Reading.mag
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Reading.stress
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Reading.slope
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Reading.rate
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Placed.reading
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Light.lit
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.phase_span
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Placed.lift
