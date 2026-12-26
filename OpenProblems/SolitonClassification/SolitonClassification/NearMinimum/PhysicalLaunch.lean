import SolitonClassification.NearMinimum.DrivenMotion

/-! # The radial turn and the driven wave are sections of the same physical curve -/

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

variable {l : Launch} {σ t b k a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile} {f : ℝ → ℝ}

theorem direction_d (a : HasDerivAt f c t) :
    HasDerivAt (fun t => ray (f t)) (ray (f t)*(c*Complex.I)) t :=
  (a.ofReal_comp.mul_const Complex.I).cexp

theorem recover {T : ℝ → ℂ} (i : f 0=0)
    (h : ∀ t≥0, ∃ c, HasDerivAt f c t ∧ HasDerivAt T (T t*(c*Complex.I)) t)
    (g : 0≤t) : T t=T 0*ray (f t) := by
  let P := fun s => T s/ray (f s)
  have d : ∀ s∈Ici 0, HasDerivAt P 0 s := by
    intro s j
    obtain ⟨c,a,k⟩ := h s j
    apply (k.div (direction_d a) (ray_ne _)).congr_deriv
    ring
  have b : P t=P 0 := by
    refine (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
      (𝕜:=ℝ) (f:=P) (fun s j => (d s j).differentiableAt.differentiableWithinAt)
      ?_ g (self_mem_Ici)
    intro s j
    rw [((d s j).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ _ j))]
    ext
    simp
  simpa only [P,i,ray_zero,div_one,div_eq_iff (ray_ne _)] using b

theorem sample_turn (p : Profile) (u : HasDerivAt f c t) :
    HasDerivAt (fun t => p.T (f t))
      (p.T (f t)*((c*p.c.k (f t):ℝ)*Complex.I)) t := by
  apply ((Radial.turns p _).scomp t u).congr_deriv
  rw [Complex.real_smul,Complex.ofReal_mul]
  ring

theorem radial_turn (p : Profile) (x : ℝ) (i : e^2=1) (g : 0≤s) :
    p.T (x+e*s)=p.T x*ray (Center.angle (leg p x e) (time s)) := by
  let f := fun t => x+e*length t
  have h := leg_flow p x i
  have d : ∀ t≥0, ∃ c, HasDerivAt (Center.angle (leg p x e)) c t ∧
      HasDerivAt (fun t => p.T (f t)) (p.T (f t)*(c*Complex.I)) t := by
    intro t j
    refine ⟨_,h.angle j,?_⟩
    apply (sample_turn p (((dlength j).const_mul e).const_add x)).congr_deriv
    change _=p.T (x+e*length t)*(↑(e*p.c.k (x+e*length t)/scale t:ℝ)*Complex.I)
    rw [show e*(scale t)⁻¹*p.c.k (x+e*length t)=e*p.c.k (x+e*length t)/scale t by ring]
  simpa only [f,length_time g,length_zero,mul_zero,add_zero] using
    recover (by simp [Center.angle]) d (time_nn g)

end Cubic

end

/-! ## Arclength jets and tangent turns on the original curve -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b k a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile} {f : ℝ → ℝ}
open Excess
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}

/-- Identify the driven launch with a particular physical leg. -/
structure Placed (l : Launch) (p : Profile) (x e r R : ℝ) : Prop where
  sign : e^2=1
  length : 0≤r
  ref : 0<R
  seed : l.z=(leg p x e).jet (time r)
  power : l.P=Cubic.power r R
  drive : l.drive=p.a*(scale (time r))⁻¹^4
  torque : l.torque=p.b*(scale (time r))⁻¹^4

theorem placed {P : ℕ → Profile} {y u R : ℕ → ℝ} {n : ℕ} (i : e^2=1)
    (j : 0≤Radial.run (P n) (y n) e (u n)) (a : 0<R n) :
    Placed (launch R (Radial.family P y e u) n) (P n) (y n) e
      (Radial.run (P n) (y n) e (u n)) (R n) :=
  ⟨i,j,a,rfl,rfl,drive_size a _,torque_size a _⟩

def place (x e r t : ℝ) := base x e r+e*shrink r*t

namespace Placed
variable (q : Placed l p x e r R)
include q

theorem curve : l.curve=lens p x e r := by
  have i : (e*shrink r)^4=(scale (time r))⁻¹^4 := by
    rw [mul_pow,show e^4=1 by rw [show 4=2*2 from rfl,pow_mul,q.sign,one_pow],
      one_mul,scale_time q.length,Radial.shrink]
  funext t
  have h := shift (Radial.lens_solves p x e r) 0 t
  rw [zero_add,Radial.lens_zero,i,mul_comm _ p.a,mul_comm _ p.b,
    ←q.drive,←q.torque,←at_time _ _ _ q.length,←q.seed] at h
  exact h.symm

theorem read (t : ℝ) :
    l.curve t=rescale (e*shrink r) (jet p (place x e r t)) := by rw [q.curve];rfl

theorem tangent (i : 0≤t) :
    p.T (place x e r t)=p.T x*ray (Center.angle (leg p x e) (time r)+l.integral t) := by
  have h : ∀ s≥0, ∃ c, HasDerivAt l.integral c s ∧
      HasDerivAt (fun s => p.T (place x e r s)) (p.T (place x e r s)*(c*Complex.I)) s := by
    intro s _
    refine ⟨_,l.integral_d s,?_⟩
    have j : HasDerivAt (place x e r) (e*shrink r) s := by
      apply (((hasDerivAt_id' s).const_mul (e*shrink r)).const_add (base x e r)).congr_deriv
      rw [mul_one]
    rw [q.read]
    exact sample_turn p j
  have v := recover l.integral_zero h i
  rw [show place x e r 0=x+e*r by simp [place,Radial.base],radial_turn _ _ q.sign q.length,
    mul_assoc,←ray_add] at v
  exact v

end Placed
end Cubic

end

/-! ## Exact dimensional scaling of the stress and the two projections -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b k a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile} {f : ℝ → ℝ}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Spiral.Frame (mag root along across impact)

theorem mag_scale (r : ℝ) (v : Vector4) : mag (rescale r v)=r^2*mag v := by
  apply (sq_eq_sq₀ (Frame.mag0 _) (mul_nonneg (sq_nonneg _) (Frame.mag0 _))).mp
  rw [Frame.mag_sq,mul_pow,Frame.mag_sq]
  simp [rescale]
  ring

theorem root_scale (i : e^2=1) (j : 0≤r) (v : Vector4) :
    root (rescale (e*r) v)=r*root v := by
  have u (z : Vector4) : 0≤root z := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (u _) (mul_nonneg j (u _))).mp
  rw [Frame.root_sq,mul_pow,Frame.root_sq,mag_scale,mul_pow,i,one_mul]

theorem along_scale (p : r≠0) (v : Vector4) : along (rescale r v)=r^3*along v := by
  have h : Frame.rad (rescale r v)=r^2*(r^3*Frame.rad v) := by
    simp [Frame.rad,rescale]
    ring
  rw [Frame.along,mag_scale,h,mul_div_mul_left _ _ (pow_ne_zero 2 p),
    Frame.along,mul_div_assoc]

theorem across_scale (p : r≠0) (v : Vector4) : across (rescale r v)=r^3*across v := by
  have h : Frame.side (rescale r v)=r^2*(r^3*Frame.side v) := by
    simp [Frame.side,rescale]
    ring
  rw [Frame.across,mag_scale,h,mul_div_mul_left _ _ (pow_ne_zero 2 p),
    Frame.across,mul_div_assoc]

theorem impact_scale (i : e^2=1) (j : 0<r) (v : Vector4) :
    impact (rescale (e*r) v)=e*r^4*impact v := by
  have p : e≠0 := fun a => by simp [a] at i
  rw [Frame.impact,root_scale i j.le,across_scale (mul_ne_zero p j.ne'),Frame.impact,
    mul_pow,pow_succ e,i]
  ring

theorem power_cancel (h : 0≤r) (R : ℝ) :
    (power r R)⁻¹*shrink r^4=rate R^2 := by
  have a := scale_pos (time_nn h)
  have f : shrink r=(scale (time r))⁻¹ := by rw [scale_time h];rfl
  rw [power,←inv_pow,inv_inv,f,rate,div_eq_mul_inv]
  field_simp

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.recover
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.radial_turn
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.placed
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Placed.read
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Placed.tangent
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.root_scale
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.impact_scale
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.power_cancel
