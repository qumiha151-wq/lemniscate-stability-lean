import SolitonClassification.Spiral.RotatingClock
import SolitonClassification.Limits.ArcCorrector

/-! # Exact mean drift of the transverse coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

namespace Arc
variable (w : Arc L A q K)

def work (t : ℝ) := Frame.flux w.zoom (w.fast t)/w.R^6
def average (t : ℝ) := √2*(excess (w.phase t)/w.R^6 + γ*w.phaseScale t)
def speed := w.b*w.R^2

theorem identity (t : ℝ) :
    impact (w.zoom (w.fast t)) = remnant w (w.fast t) + w.speed*w.work t := by
  unfold remnant Frame.residual speed work slow
  have p := w.pos
  field_simp
  ring

theorem work_d (t : ℝ) :
    HasDerivAt w.work (drift (w.zoom (w.fast t))/w.R^2) t := by
  have h : HasDerivAt w.fast (w.R^4) t := by simpa using
    (show HasDerivAt w.fast _ t from (hasDerivAt_id' t).const_mul (w.R^4))
  apply (((Frame.flux_d w.system _).comp t h).div_const (w.R^6)).congr_deriv
  have p := w.pos
  field_simp

theorem curvature_link (t : ℝ) : w.motion.K t=w.zoom (w.fast t) 0/w.R^2 := by
  have x : w.time t=w.station (w.fast t) := by rw [←w.time_eq,w.elapsed_fast]
  have p := w.pos
  change w.x.k (w.time t)/w.R^3=_
  rw [x]
  simp [zoom]
  field_simp

theorem root_link (t : ℝ) : root (w.zoom (w.fast t))/w.R^2=Real.sqrt (w.motion.w t) := by
  have p := w.pos
  refine (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) (by positivity))
    (Real.sqrt_nonneg _)).mp ?_
  rw [div_pow,Real.sq_sqrt (Frame.mag0 _),Real.sq_sqrt (show 0≤w.motion.w t from norm_nonneg _),
    Motion.w,←w.mag_fast,slow]
  field_simp

theorem rate_identity (t : ℝ) : drift (w.zoom (w.fast t))/w.R^2 =
    √2*(w.motion.m t)^2*w.physical t := by
  rw [physical,Motion.m,Motion.r,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),
    ←w.root_link,w.curvature_link]
  unfold Frame.drift Frame.shape
  have p := w.pos
  by_cases d : root (w.zoom (w.fast t))=0
  · simp [d]
  field_simp


end Arc

end

/-! ## Using the bounded periodic primitive to average the transverse drift -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

namespace Clear
variable (h : Clear w T)
include h

theorem average_d (i : t ∈ Icc (0:ℝ) T) :
    HasDerivAt w.average (√2*(w.motion.m t)^2*w.rate t) t := by
  apply (((((excess_d _).comp t (h.derivative i)).div_const (w.R^6)).add
    ((h.dscale i).const_mul γ)).const_mul (√2)).congr_deriv
  rw [(h.identify i).1]
  unfold Arc.rate
  ring

theorem compare (k : Corridor w D T) (i : t ∈ Icc (0:ℝ) T) :
    |w.work t-w.average t+w.average 0| ≤ √2*((2+T)*D/w.R^2)*T := by
  have f := Ray.travel (f := fun x => w.work x-w.average x)
    (C := √2*((2+T)*D/w.R^2)) i.1 (by
      intro x j
      have l : x ∈ Icc (0:ℝ) T := ⟨j.1,j.2.trans i.2⟩
      refine ⟨_,(w.work_d x).sub (h.average_d l),?_⟩
      rw [w.rate_identity,←mul_sub,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (sq_nonneg _),abs_sub_comm]
      have m : (w.motion.m x)^2 ≤ 1 := by
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (w.motion.m_bound (h.pos l)) 2
      exact mul_le_mul (mul_le_of_le_one_right (Real.sqrt_nonneg _) m) (k.clock l)
        (abs_nonneg _) (Real.sqrt_nonneg _))
  have a : w.work 0=0 := by simp [Arc.work,Arc.fast,Frame.flux]
  rw [a,zero_sub,sub_neg_eq_add,sub_zero] at f
  have u := h.time
  have d := k.pos
  have p := w.pos
  exact f.trans (mul_le_mul_of_nonneg_left i.2 (by positivity))

end Clear

end

/-! ## The signed return offset including the accumulated drift -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

def primitive (t : ℝ) := √2*(γ*Ray.mass t)
def offset (w : Arc L A q K) (t : ℝ) := impact (w.zoom (w.fast t))

namespace Far
variable (e : Far z B)
include e

theorem excess_zero (y : ℕ → ℝ) :
    Tendsto (fun n => excess ((z n).phase (y n))/(z n).R^6) atTop (𝓝 0) := by
  obtain ⟨H,_,k⟩ := periodic_scalar
    (continuous_iff_continuousAt.mpr fun x => (excess_d x).continuousAt) excess_p
  apply squeeze_zero_norm _ ((e.power (i:=6) (by decide)).const_div_atTop H)
  intro n
  have p := (z n).pos
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0<(z n).R^6 by positivity)]
  exact div_le_div_of_nonneg_right (k _) (by positivity)

theorem phase_at (u : 0<T) (v : T<endTime) (h : Tendsto y atTop (𝓝 t))
    (i : ∀ᶠ n in atTop, y n ∈ Icc 0 T) :
    Tendsto (fun n => (z n).phaseScale (y n)) atTop (𝓝 (Ray.mass t)) :=
  (e.phase_uniform u v).tendsto_comp Ray.mass_cont.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨h,i⟩)

theorem average_at (u : 0<T) (v : T<endTime) (h : Tendsto y atTop (𝓝 t))
    (i : ∀ᶠ n in atTop, y n ∈ Icc 0 T) :
    Tendsto (fun n => (z n).average (y n)) atTop (𝓝 (primitive t)) := by
  simpa only [zero_add,primitive,Arc.average] using
    ((e.excess_zero y).add ((e.phase_at u v h i).const_mul γ)).const_mul (√2)

theorem work_at (u : 0<T) (v : T<endTime) (h : Tendsto y atTop (𝓝 t))
    (i : ∀ᶠ n in atTop, y n ∈ Icc 0 T) :
    Tendsto (fun n => (z n).work (y n)) atTop (𝓝 (primitive t)) := by
  obtain ⟨D,_,k⟩ := e.corridor u v
  have m := ((e.power (i:=2) (by decide)).const_div_atTop ((2+T)*D)).const_mul (√2)
  have l : Tendsto (fun n => (z n).work (y n)-(z n).average (y n)+(z n).average 0)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => √2*((2+T)*D/(z n).R^2)*T)
      atTop (𝓝 0) by simpa only [mul_zero,zero_mul] using m.mul_const T)
    filter_upwards [e.clear u v,k,i] with n a b c
    rw [Real.norm_eq_abs]
    exact a.compare b c
  have a := e.average_at u v (y:=fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun _ => left_mem_Icc.mpr u.le)
  rw [show primitive 0=0 by simp [primitive]] at a
  simpa only [add_sub_cancel_right,sub_add_cancel,sub_zero,zero_add] using
    (l.sub a).add (e.average_at u v h i)

theorem offset_at (g : Inlet q p) (u : 0<t) (v : t<endTime) (h : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => offset (z n) (y n)) atTop (𝓝 (g.coefficient+B*primitive t)) := by
  obtain ⟨T,i,j⟩ := exists_between v
  have d := e.work_at (u.trans i) j h (h.eventually (Icc_mem_nhds u i))
  apply ((e.drift_removed g u v h).add (e.speed.mul d)).congr
  intro n
  exact ((z n).identity _).symm

end Far

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Arc.identity
#print axioms ClosedSimilarity.Limits.Spiral.Arc.work_d
#print axioms ClosedSimilarity.Limits.Spiral.Arc.rate_identity
#print axioms ClosedSimilarity.Limits.Spiral.Clear.average_d
#print axioms ClosedSimilarity.Limits.Spiral.Clear.compare
#print axioms ClosedSimilarity.Limits.Spiral.Far.work_at
#print axioms ClosedSimilarity.Limits.Spiral.Far.offset_at
