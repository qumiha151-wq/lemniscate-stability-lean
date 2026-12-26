import SolitonClassification.NearMinimum.TerminalRigidity

/-! # The central angular primitive and the physical equation in arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Passage

namespace Center
variable {f g : Leg} {x s t a b C r L e : ℝ}

/-- The fourth component is decoupled in the straight limit. -/
structure Straight (f : Leg) : Prop where
  cont : Past.ContinuousLeg f
  k : ∀ t≥0, |f.k t|≤tail t
  v : ∀ t≥0, |f.v t|≤tail t
  F : ∀ t≥0, |f.F t|≤tail t
  dk : ∀ t>0, HasDerivAt f.k (f.v t-ν t*f.k t/3) t
  dv : ∀ t>0, HasDerivAt f.v (f.F t-2*ν t*f.v t/3) t
  dF : ∀ t>0, HasDerivAt f.F (axial t*f.k t-ν t*f.F t) t

theorem tail_zero_limit : Tendsto tail atTop (𝓝 0) := by
  unfold tail
  simpa only [zero_pow (by decide : 3≠0)] using χ_limit.pow 3

theorem tail_eval (d : ℕ → ℝ) (l : Tendsto d atTop atTop) (t : ℝ) :
    Tendsto (fun n => envelope (d n) t) atTop (𝓝 (tail t)) := by
  have m := (tendsto_atTop_add_const_right _ (-t) l)
  have k := (tail_zero_limit.comp m).const_add (tail t)
  rw [add_zero] at k
  simpa only [envelope,sub_eq_add_neg,Function.comp_def] using k

end Center
end Passage

end

/-! ## Every central secant limit solves the straight linearization -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem front_at (h : Front d w z X) (m : 0≤x) :
    Tendsto (fun n => start d w z n x) atTop (𝓝 (X x)) :=
  Windows.Limit.moving h tendsto_const_nhds
    ((p.left.long.eventually (eventually_ge_atTop x)).mono fun _ i => ⟨m,i⟩)

theorem front_bound (h : Front d w z X) (m : 0≤x) :
    |X x 0|≤tail x ∧ |X x 1|≤tail x ∧ |X x 2|≤tail x := by
  have a := p.front_at h m
  have k := Center.tail_eval _ p.left.long x
  refine ⟨le_of_tendsto_of_tendsto (a.apply_nhds 0).abs k ?_,
    le_of_tendsto_of_tendsto (a.apply_nhds 1).abs k ?_,
    le_of_tendsto_of_tendsto (a.apply_nhds 2).abs k ?_⟩ <;>
    filter_upwards [p.bound,p.left.long.eventually (eventually_ge_atTop x)] with n b i <;>
    have g := b.components (show x∈Icc 0 (w.duration n) from ⟨m,i⟩) <;> rw [one_mul] at g
  · exact g.1
  · exact g.2.1
  exact g.2.2

theorem straight (h : Front d w z X) : Center.Straight (unpack X) := by
  refine ⟨parts (Windows.Limit.cont h),fun _ i => (p.front_bound h i).1,
    fun _ i => (p.front_bound h i).2.1,fun _ i => (p.front_bound h i).2.2,?_,?_,?_⟩
  · intro t i
    apply (hasDerivAt_pi.mp (p.front_d h i) 0).congr_deriv
    simp [linear,field,unpack]
  · intro t i
    apply (hasDerivAt_pi.mp (p.front_d h i) 1).congr_deriv
    simp [linear,field,unpack,cubic]
  intro t i
  apply (hasDerivAt_pi.mp (p.front_d h i) 2).congr_deriv
  simp [linear,field,unpack]

end Aligned
end Compare
end Passage

end

/-! ## A convergent primitive of the central curvature variation -/

section
open Excess Spiral
namespace Passage

namespace Center
variable {f g : Leg} {x s t a b C r L e : ℝ}

/-- The extension to negative arguments fixes a convenient total real function.
The derivative from time zero uses only the physical side of the leg. -/
def angle (f : Leg) (t : ℝ) := ∫ x in (0:ℝ)..t, f.k (max 0 x)

@[simp] theorem angle_zero (f : Leg) : angle f 0=0 := by simp [angle]

theorem angle_d (c : ContinuousOn f.k (Ici 0)) (i : 0≤t) :
    HasDerivAt (angle f) (f.k t) t := by
  have h : Continuous (fun x : ℝ => f.k (max 0 x)) :=
    c.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have k := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  rw [max_eq_right i] at k
  exact k

theorem cost (c : Continuous f.k) (p : ∀ t≥0, |f.k t|≤C*tail t)
    (i : 0≤s) (j : s≤t) :
    |angle f t-angle f s|≤2000*C*(χ s-χ t) := by
  have a := Ray.rises (f:=fun x => -2000*C*χ x-angle f x) j (by
    intro x k
    have e := i.trans k.1
    exact ⟨_,((χ_d e).const_mul (-2000*C)).sub (angle_d c.continuousOn e),
      by linarith only [(abs_le.mp (p _ e)).2]⟩)
  have b := Ray.rises (f:=fun x => -2000*C*χ x+angle f x) j (by
    intro x k
    have e := i.trans k.1
    exact ⟨_,((χ_d e).const_mul (-2000*C)).add (angle_d c.continuousOn e),
      by linarith only [(abs_le.mp (p _ e)).1]⟩)
  rw [abs_le]
  constructor <;> linarith only [a,b]

theorem converges (c : Continuous f.k) (p : ∀ t≥0, |f.k t|≤C*tail t)
    (g : 0≤C) : ∃ L, Tendsto (angle f) atTop (𝓝 L) := by
  apply CompleteSpace.complete
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε e
  have h := χ_limit.const_mul (2000*C)
  rw [mul_zero] at h
  obtain ⟨T,u⟩ := ((h.eventually_lt_const e).and
    (eventually_ge_atTop 0)).exists_forall_of_atTop
  have k {x y} (a : T≤x) (b : x≤y) : dist (angle f x) (angle f y)<ε := by
    rw [dist_comm,Real.dist_eq]
    exact lt_of_le_of_lt (cost c p (u x a).2 b)
      (by linarith only [(u x a).1,mul_nonneg g (χ_pos ((u x a).2.trans b)).le])
  refine ⟨angle f '' Ici T, image_mem_map (Ici_mem_atTop T),?_⟩
  rintro _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩
  rcases le_total x y with l|l
  · exact k a l
  rw [dist_comm]
  exact k b l

theorem angle_lip (p : Straight f) (i : 0≤s) (j : s≤t) :
    |angle f t-angle f s|≤2000*(χ s-χ t) := by
  simpa using cost p.cont.k (C:=1) (fun _ k => by simpa using p.k _ k) i j

theorem angle_limit (p : Straight f) : ∃ L, Tendsto (angle f) atTop (𝓝 L) :=
  converges p.cont.k (C:=1) (fun _ k => by simpa using p.k _ k) zero_le_one

end Center
end Passage

end

/-! ## Exact conversion to the physical equation in arclength -/

section
open Excess Spiral
namespace Passage

namespace Center
variable {f g : Leg} {x s t a b C r L e : ℝ}

theorem dtime (i : 0≤s) : HasDerivAt time (scale (time s)) s := by
  have y : 0<1+s := by linarith
  apply (((((hasDerivAt_id' s).const_add 1).rpow_const (p:=(4:ℝ)/3)
    (Or.inl y.ne')).sub_const 1).const_mul (3/4)).congr_deriv
  rw [scale_time i,show (4:ℝ)/3-1=1/3 by norm_num]
  ring

def kArc (f : Leg) (s : ℝ) := scale (time s)*f.k (time s)
def vArc (f : Leg) (s : ℝ) := scale (time s)^2*f.v (time s)
def fArc (f : Leg) (s : ℝ) := scale (time s)^3*f.F (time s)

namespace Straight
variable (p : Straight f)
include p

theorem dkArc (i : 0<s) : HasDerivAt (kArc f) (vArc f s) s := by
  have h := time_pos i
  apply ((((ds h.le).mul (p.dk _ h))).comp s (dtime i.le)).congr_deriv
  unfold vArc
  ring

theorem dvArc (i : 0<s) : HasDerivAt (vArc f) (fArc f s) s := by
  have h := time_pos i
  apply ((((ds h.le).pow 2).mul (p.dv _ h)).comp s (dtime i.le)).congr_deriv
  simp only [Pi.pow_apply,fArc]
  ring

theorem dfArc (i : 0<s) : HasDerivAt (fArc f) (s*kArc f s) s := by
  have h := time_pos i
  apply ((((ds h.le).pow 3).mul (p.dF _ h)).comp s (dtime i.le)).congr_deriv
  have r := scale_pos h.le
  have y := length_time i.le
  unfold length at y
  have e : scale (time s)^3*axial (time s)=s := by
    rw [axial,mul_sub,mul_one,mul_inv_cancel₀ (pow_pos r 3).ne']
    exact y
  simp only [kArc,Pi.pow_apply]
  linear_combination scale (time s)*f.k (time s)*e

def mode : Core.Mode where
  θ s := angle f (time s)
  k := kArc f
  v := vArc f
  F := fArc f
  at_zero := by
    have a := (dtime (le_refl 0)).continuousAt
    have b := (ds (time_nn (le_refl 0))).continuousAt
    exact ⟨(angle_d p.cont.k.continuousOn (time_nn (le_refl 0))).continuousAt.comp a,
      (b.mul p.cont.k.continuousAt).comp a,((b.pow 2).mul p.cont.v.continuousAt).comp a,
      ((b.pow 3).mul p.cont.F.continuousAt).comp a⟩
  dθ s i := by
    apply ((angle_d p.cont.k.continuousOn (time_nn i.le)).comp s (dtime i.le)).congr_deriv
    exact mul_comm _ _
  dk _ := p.dkArc
  dv _ := p.dvArc
  dF _ := p.dfArc

end Straight
end Center
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Center.tail_eval
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.straight
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Center.angle_lip
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Center.angle_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Center.Straight.dfArc
