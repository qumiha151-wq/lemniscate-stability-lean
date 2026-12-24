import SolitonClassification.Spiral.StressMatching
import SolitonClassification.Ray.RunEquations
import SolitonClassification.Ray.OpenCompactness

/-! # The rotating return as a compact family of open slow motions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
namespace Arc
variable (w : Arc L A q K)

def time (t : ℝ) := w.R^3*(1+t)
def factor : ℂ := 1+w.b*Complex.I
def slow := 1/w.R^4

theorem dt (t : ℝ) : HasDerivAt w.time (w.R^3) t := by
  apply (((hasDerivAt_id' t).const_add 1).const_mul (w.R^3)).congr_deriv
  simp

theorem nc : (w.R:ℂ) ≠ 0 := by exact_mod_cast w.pos.ne'

theorem project (t : ℝ) :
    ((F w.x (w.time t)/w.R^3:ℝ):ℂ)*Complex.I*dir w.x (w.time t) =
      (dir w.x (w.time t)^2 * conj (w.factor*w.path (1+t)) - w.factor*w.path (1+t))/2 := by
  let s := w.time t
  have h : dir w.x s * conj (dir w.x s) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,dir_norm]; simp
  change ((F w.x s/w.R^3:ℝ):ℂ)*_ * dir w.x s =
    (dir w.x s^2*conj (w.factor*(vec w.x s/(w.R:ℂ)^3)) - w.factor*(vec w.x s/(w.R:ℂ)^3))/2
  have a := w.nc
  have g : w.factor*vec w.x s = ((G w.x s:ℂ)-F w.x s*Complex.I)*dir w.x s := by
    simpa only [factor,Complex.ofReal_one] using support_vec w.x s
  rw [←mul_div_assoc,g]
  simp only [map_div₀,map_pow,map_mul,map_sub,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_div,Complex.ofReal_pow]
  field_simp
  linear_combination -(dir w.x s)*((G w.x s:ℂ)+F w.x s*Complex.I)*h

def motion : Motion where
  h := w.R^6
  hp := pow_pos w.pos _
  D := w.factor
  Y t := w.path (1+t)
  T t := dir w.x (w.time t)
  K t := w.x.k (w.time t)/w.R^3
  J t := w.x.v (w.time t)/w.R^6
  F t := F w.x (w.time t)/w.R^3
  unit t := dir_norm w.x _
  dY t := by
    have p := w.nc
    apply (((vec_d w.x _).scomp t (w.dt t)).div_const ((w.R:ℂ)^3)).congr_deriv
    rw [Complex.real_smul,Complex.ofReal_pow]
    field_simp
  dT t := by
    have p := w.nc
    apply ((dir_d w.x _).scomp t (w.dt t)).congr_deriv
    rw [Complex.real_smul]
    push_cast
    field_simp
  dK t := by
    have r := w.pos
    apply (((w.x.dk _).comp t (w.dt t)).div_const (w.R^3)).congr_deriv
    field_simp
  dJ t := by
    have r := w.pos
    apply (((bend w.x _).comp t (w.dt t)).div_const (w.R^6)).congr_deriv
    field_simp
  project := w.project

theorem motionW (t : ℝ) : w.motion.W t = w.force (1+t) := by
  unfold Motion.W force stress
  simp only [motion,time]
  push_cast
  have p := w.nc
  field_simp

theorem motionY (t : ℝ) : w.motion.Y t = w.path (1+t) := rfl

end Arc

end

/-! ## Open initial data and uniform generator bounds -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
structure Start (z : Motion) : Prop where
  unit : ‖z.D‖ ≤ 2
  point : ‖z.Y 0‖ ≤ 2
  stress : ‖z.W 0‖ ≤ 2

namespace Arc
variable (w : Arc L A q K)

theorem pitch_one : |w.b|≤1 := by linarith only [w.box.small,w.strip.speed]

theorem factor_bound : ‖w.factor‖≤2 := by
  unfold factor
  have y := norm_add_le (1:ℂ) (w.b*Complex.I)
  simp only [norm_one,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one] at y
  linarith only [y,w.pitch_one]

theorem baseY : ‖w.motion.Y 0‖≤1 := by
  have h := w.vec_lip (w.R^3) 0
  have g := w.pos
  have k : 0<w.R^3 := by positivity
  rw [w.zero,sub_zero,sub_zero,abs_of_pos k] at h
  rw [w.motionY,add_zero,path,mul_one,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos g,div_le_one k]
  exact h

theorem baseW : ‖w.motion.W 0‖≤2/w.R^4 := by
  rw [w.motionW,add_zero]
  exact w.force_cap ⟨zero_le_one,le_rfl⟩

theorem start : Start w.motion :=
  ⟨w.factor_bound,w.baseY.trans (by norm_num),
    w.baseW.trans (div_le_self (by norm_num) (one_le_pow₀ w.rn))⟩

theorem slow_pos : 0<w.slow := by
  have h := w.pos
  unfold slow
  positivity

theorem system : Solves (driven w.slow (w.slow*w.b)) w.zoom := by
  rw [slow,show 1/w.R^4*w.b=w.b/w.R^4 by ring]
  exact w.zoom_d

end Arc

end

/-! ## Polynomial bounds for open motions of generator norm at most two -/

section
namespace Start

variable {z : Motion} (p : Start z)

theorem shiftY (z : Motion) (t : ℝ) : ‖z.Y t-z.Y 0‖ ≤ |t| := by
  have h : ‖z.Y t - z.Y 0‖ ≤ 1*‖t-0‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := z.Y) (f' := z.T) (fun s _ => (z.dY s).hasDerivWithinAt)
      (fun s _ => (z.unit s).le) (mem_univ _) (mem_univ _)
  simpa using h

include p

theorem point_bound (t : ℝ) : ‖z.Y t‖ ≤ 2+|t| := by
  have h := shiftY z t
  have i := norm_add_le (z.Y t - z.Y 0) (z.Y 0)
  rw [sub_add_cancel] at i
  linarith only [p.point,i,h]

theorem force_bound (t : ℝ) : |z.F t| ≤ 2*(2+|t|) := by
  exact (z.F_bound t).trans (mul_le_mul p.unit (p.point_bound t) (norm_nonneg _) (by norm_num))

theorem shiftW (t : ℝ) : ‖z.W t-z.W 0‖ ≤ 2*(2+|t|)*|t| := by
  have w := abs_nonneg t
  have h : ‖z.W t - z.W 0‖ ≤ 2*(2+|t|)*‖t-0‖ :=
    (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := z.W) (f' := fun s => (z.F s:ℂ)*Complex.I*z.T s)
      (fun s _ => (z.W_d s).hasDerivWithinAt)
      (fun s hs => by
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,z.unit,mul_one]
        exact (p.force_bound s).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (abs_le.mpr hs)) (by norm_num)))
      ⟨neg_nonpos.mpr w,w⟩ ⟨neg_abs_le t,le_abs_self _⟩
  simpa using h

theorem stress_bound (t : ℝ) : ‖z.W t‖ ≤ 2+2*(2+|t|)*|t| := by
  have h := p.shiftW t
  have i := norm_add_le (z.W t - z.W 0) (z.W 0)
  rw [sub_add_cancel] at i
  linarith only [p.stress,i,h]
end Start

end

/-! ## Local compactness for open motions with generators converging to the identity -/

section
open Ray (denom denom_pos denom_abs state field packed packed_d velocity)

namespace Start

variable {z : Motion} (p : Start z)
include p

theorem state_bound (t : ℝ) : ‖state z t‖ ≤ 8*denom t := by
  rw [state,Prod.norm_def]
  have h := denom_abs t
  unfold denom at *
  apply max_le
  · linarith only [h,p.point_bound t,sq_nonneg t]
  · linarith only [h,p.stress_bound t,sq_abs t,sq_nonneg t]

theorem field_bound (t : ℝ) : ‖Ray.field z t‖ ≤ 8*denom t := by
  simp only [Ray.field,Prod.norm_def,z.unit,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,mul_one]
  have h := denom_abs t
  unfold denom at *
  exact max_le (by linarith only [sq_nonneg t])
    (by linarith only [h,p.force_bound t,sq_nonneg t])

theorem packed_bound (t : ℝ) : ‖packed z t‖ ≤ 16 := by
  have a := denom_pos t
  rw [packed,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a),inv_mul_le_iff₀ a,mul_comm]
  linarith only [p.state_bound t,a]

theorem velocity_bound (t : ℝ) : ‖velocity z t‖ ≤ 16 := by
  have a := denom_pos t
  have h : ‖(-(2*t)/denom t^2) • state z t‖ ≤ 8 := by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by positivity : 0 < denom t^2),
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (mul_le_mul (denom_abs t) (p.state_bound t) (norm_nonneg _) a.le).trans
      (le_of_eq (by ring))
  have k : ‖(denom t)⁻¹ • Ray.field z t‖ ≤ 8 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a),inv_mul_le_iff₀ a,mul_comm]
    exact p.field_bound t
  exact (norm_add_le _ _).trans ((add_le_add k h).trans (by norm_num))

theorem packed_lip (s t : ℝ) : dist (packed z s) (packed z t) ≤ 16*dist s t := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := velocity z) (fun r _ => (packed_d z r).hasDerivWithinAt)
    (fun r _ => p.velocity_bound r) (mem_univ _) (mem_univ _)

end Start

theorem open_compact {z : ℕ → Motion} (o : ∀ n, Start (z n))
    (unit : Tendsto (fun n => (z n).D) atTop (𝓝 1))
    (fast : Tendsto (fun n => (z n).h) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W, Convergence (z ∘ φ) Y W := by
  obtain ⟨φ,i,f,g⟩ := compact_family (f := fun n => packed (z n))
    (by norm_num : (0:ℝ) < 16) (fun n => (o n).packed_bound) (fun n => (o n).packed_lip)
  have d (t : ℝ) : Tendsto (fun p => state (z (φ p.1)) p.2) (focus t)
      (𝓝 (denom t • f t)) := by
    have y : Continuous denom := by unfold denom; fun_prop
    have c := (y.tendsto t).comp (tendsto_snd (f := (atTop : Filter ℕ)))
    apply (c.smul (g t)).congr
    intro p
    exact smul_inv_smul₀ (denom_pos p.2).ne' (state (z (φ p.1)) p.2)
  refine ⟨φ,i,fun t => (denom t • f t).1,fun t => (denom t • f t).2,
    fast.comp i.tendsto_atTop,?_,fun t => (continuous_fst.tendsto _).comp (d t),
    fun t => (continuous_snd.tendsto _).comp (d t)⟩
  exact unit.comp i.tendsto_atTop

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Arc.motion
#print axioms ClosedSimilarity.Limits.Spiral.Arc.motionW
#print axioms ClosedSimilarity.Limits.Spiral.Arc.start
#print axioms ClosedSimilarity.Limits.Spiral.Arc.system
#print axioms ClosedSimilarity.Limits.Spiral.Start.shiftY
#print axioms ClosedSimilarity.Limits.Spiral.Start.shiftW
#print axioms ClosedSimilarity.Limits.Spiral.Start.stress_bound
#print axioms ClosedSimilarity.Limits.Spiral.open_compact
