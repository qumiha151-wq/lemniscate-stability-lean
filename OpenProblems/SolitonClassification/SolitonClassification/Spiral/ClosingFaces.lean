import SolitonClassification.Spiral.TransverseDrift
import SolitonClassification.Ray.ReturnBracket
import SolitonClassification.Limits.HalfWave

/-! # Analytic signs and the exact meaning of the three terminal equations -/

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

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

def projection (w : Arc L A q K) (t : ℝ) := w.slow * Frame.rad (w.zoom (w.fast t))

theorem projected (w : Arc L A q K) (t : ℝ) :
    projection w t = (w.motion.D*w.motion.Y t * conj (w.motion.W t)).re := by
  have a := w.stress_link (w.fast t)
  have b := w.support_link (w.fast t)
  rw [w.elapsed_fast] at a b
  let x := dir w.x (w.station (w.fast t))
  have h : x*conj x=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [x]
  rw [show w.motion.D=w.factor from rfl,a,b,map_mul,map_mul,Complex.conj_ofReal]
  change _ = ((_ * x)*(_ * (_ * conj x))).re
  rw [show ∀ u v y : ℂ, (u*x)*(v*(y*conj x))=u*v*y from fun u v y => by
    linear_combination u*v*y*h]
  rw [map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]
  simp only [projection,Frame.rad,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  ring

theorem Far.projection_at (e : Far z B) (u : t ∈ Icc (0:ℝ) endTime)
    (h : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => projection (z n) (y n)) atTop (𝓝 (-(1-γ*t)*waveHeight t)) := by
  have c := e.return_pair u h
  have j := (continuous_fst.tendsto _).comp c
  have k := (continuous_snd.tendsto _).comp c
  have f := (Complex.continuous_re.tendsto _).comp ((e.generator.mul j).mul ((continuous_star.tendsto _).comp k))
  simp only [Function.comp_def,one_mul,Complex.star_def,map_neg,Complex.conj_ofReal,
    Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,
    mul_zero,sub_zero,mul_neg,← neg_mul] at f
  simpa only [projected,Complex.mul_re,Complex.star_def] using f

end

/-! ## Choosing the two pitch faces and the phase-speed interval analytically -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

abbrev times := Icc leftTime rightTime
theorem right_pos : 0<rightTime := left_pos.trans left_right
theorem inside (i : t ∈ times) : t ∈ Ioo (0:ℝ) endTime :=
  ⟨left_pos.trans_le i.1,i.2.trans_lt right_end⟩

def low := Ray.mass leftTime/2
def high := 2*Ray.mass rightTime

theorem mass_window (i : t ∈ times) :
    Ray.mass leftTime ≤ Ray.mass t ∧ Ray.mass t ≤ Ray.mass rightTime := by
  have h := Ray.mass_strict.monotoneOn
  have k := Ioo_subset_Icc_self (inside i)
  exact ⟨h ⟨left_pos.le,left_right.le.trans right_end.le⟩ k i.1,
    h k ⟨right_pos.le,right_end.le⟩ i.2⟩

theorem mass_low : 0 < Ray.mass leftTime :=
  Ray.mass_pos ⟨left_pos,left_right.le.trans right_end.le⟩
theorem mass_high : 0 < Ray.mass rightTime := Ray.mass_pos ⟨right_pos,right_end.le⟩

theorem low_pos : 0<low := _root_.half_pos mass_low

theorem between (i : t ∈ times) : low < Ray.mass t ∧ Ray.mass t < high := by
  obtain ⟨a,b⟩ := mass_window i
  unfold low high
  constructor <;> linarith only [a,b,mass_low,mass_high]

theorem low_high : low<high := by
  obtain ⟨a,b⟩ := between (left_mem_Icc.mpr left_right.le)
  exact a.trans b

theorem primitive_pos (i : t ∈ times) : 0 < primitive t := by
  have k := mass_low.trans_le (mass_window i).1
  have h := γ_pos
  unfold primitive
  positivity

structure PitchRange (q a b : ℝ) : Prop where
  pos : 0<a
  gap : a<b
  left : ∀ {p} (h : Inlet q p), ∀ t ∈ times, h.coefficient+a*primitive t<0
  right : ∀ {p} (h : Inlet q p), ∀ t ∈ times, 0<h.coefficient+b*primitive t

theorem Inlet.bracket (h : Inlet q p) : ∃ a b : ℝ, PitchRange q a b := by
  have j := γ_pos
  have r := low_pos
  have s := low_pos.trans low_high
  have k : h.coefficient<0 := by linarith only [h.negative]
  have c := neg_pos.mpr k
  let a := -h.coefficient/(√2*(γ*high))
  let b := -h.coefficient/(√2*(γ*low))
  have u : 0<a := by unfold a; positivity
  have v : 0<b := by unfold b; positivity
  have m : a*(√2*(γ*high)) = -h.coefficient := div_mul_cancel₀ _ (by positivity)
  have n : b*(√2*(γ*low)) = -h.coefficient := div_mul_cancel₀ _ (by positivity)
  refine ⟨a,b,u,?_,?_,?_⟩
  · exact div_lt_div_of_pos_left (neg_pos.mpr k) (by positivity)
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left low_high j) (by positivity))
  · intro v f t i
    rw [f.agree h,primitive]
    have e := mul_lt_mul_of_pos_left (between i).2 (by positivity : 0<a*√2*γ)
    linarith only [e,m]
  · intro v₀ f t i
    rw [f.agree h,primitive]
    have e := mul_lt_mul_of_pos_left (between i).1 (by positivity : 0<b*√2*γ)
    linarith only [e,n]

end

/-! ## Strict opposite signs on every relevant face of the remaining box -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

structure FaceSigns (w : Arc L A q K) (a b : ℝ) : Prop where
  clear : Clear w rightTime
  left : projection w leftTime < 0
  right : 0<projection w rightTime
  clock : ∀ t ∈ times, low < w.phaseScale t ∧ w.phaseScale t < high
  negative : w.speed=a → ∀ t ∈ times, offset w t < 0
  positive : w.speed=b → ∀ t ∈ times, 0 < offset w t

namespace Far
variable (e : Far z B)
include e

theorem clock_window :
    ∀ᶠ n in atTop, ∀ t ∈ times, low < (z n).phaseScale t ∧ (z n).phaseScale t < high := by
  apply e.uniform isCompact_Icc (fun w t => low < w.phaseScale t ∧ w.phaseScale t < high)
  intro w g t i y j h
  have m := g.phase_at right_pos right_end h
    (Eventually.of_forall fun n => ⟨left_pos.le.trans (j n).1,(j n).2⟩)
  exact (m.eventually_const_lt (between i).1).and (m.eventually_lt_const (between i).2)

theorem offset_face (P : ℝ → Prop) (j : IsOpen {x | P x})
    (k : ∀ {v} (f : Inlet q v), ∀ t ∈ times, P (f.coefficient+B*primitive t)) :
    ∀ᶠ n in atTop, ∀ t ∈ times, P (offset (z n) t) := by
  apply e.uniform isCompact_Icc (fun w t => P (offset w t))
  intro v g t i y _ h
  obtain ⟨r,l,_,_⟩ := g.full_limit
  exact (g.offset_at l (inside i).1 (inside i).2 h).eventually_mem (j.mem_nhds (k l t i))

theorem signs (g : PitchRange q a b) : ∀ᶠ n in atTop, FaceSigns (z n) a b := by
  have f : ∀ᶠ n in atTop, (z n).speed=a → ∀ t ∈ times, offset (z n) t<0 := by
    by_cases r : B=a
    · subst B
      exact (e.offset_face (fun x => x<0) isOpen_Iio g.left).mono (fun _ k _ => k)
    exact (e.speed.eventually (isOpen_ne.mem_nhds r)).mono (fun _ h j => False.elim (h j))
  have m : ∀ᶠ n in atTop, (z n).speed=b → ∀ t ∈ times, 0<offset (z n) t := by
    by_cases r : B=b
    · subst B
      exact (e.offset_face (fun x => 0<x) isOpen_Ioi g.right).mono (fun _ k _ => k)
    exact (e.speed.eventually (isOpen_ne.mem_nhds r)).mono (fun _ h j => False.elim (h j))
  have i := inside (left_mem_Icc.mpr left_right.le)
  have j := inside (right_mem_Icc.mpr left_right.le)
  have u := e.projection_at (Ioo_subset_Icc_self i) (y:=fun _ => leftTime) tendsto_const_nhds
  have v := e.projection_at (Ioo_subset_Icc_self j) (y:=fun _ => rightTime) tendsto_const_nhds
  rw [Ray.left_value] at u
  rw [Ray.right_value] at v
  filter_upwards [e.clear right_pos right_end,e.clock_window,f,m,
    u.eventually_lt_const (by linarith only [Ray.height_pos i] :
      -(1/2)*waveHeight leftTime<0),
    v.eventually_const_lt (by linarith only [Ray.height_pos j] :
      0 < -(-(1/2))*waveHeight rightTime)] with n c d r s l h
  exact ⟨c,l,h,d,r,s⟩
end Far

end

/-! ## A single threshold valid for all marked arcs in a compact pitch interval -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

theorem uniform_large (L A q K : ℝ) (a b : ℝ)
    (P : Arc L A q K → Prop)
    (f : ∀ {z : ℕ → Arc L A q K} {B : ℝ}, Far z B → B ∈ Icc a b →
      (∀ n, (z n).speed ∈ Icc a b) → ∀ᶠ n in atTop, P (z n)) :
    ∃ H : ℝ, ∀ w : Arc L A q K, H≤w.R → w.speed ∈ Icc a b → P w := by
  by_contra! m
  choose z y v g using fun n : ℕ => m n
  have r := tendsto_atTop_mono y tendsto_natCast_atTop_atTop
  obtain ⟨B,k,φ,u,l⟩ := isCompact_Icc.tendsto_subseq v
  have e : Far (z ∘ φ) B := ⟨r.comp u.tendsto_atTop,l⟩
  obtain ⟨n,h⟩ := (f e k (fun _ => v _)).exists
  exact g (φ n) h

theorem PitchRange.uniform (g : PitchRange q a b) (L A K : ℝ) :
    ∃ H : ℝ, ∀ w : Arc L A q K, H≤w.R → w.speed ∈ Icc a b → FaceSigns w a b :=
  uniform_large L A q K a b (fun w => FaceSigns w a b) (fun h _ _ => h.signs g)

end

/-! ## Vanishing of the closing coordinates at a curvature zero -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

theorem Clear.stress (c : Clear w T) (i : t ∈ Icc (0:ℝ) T) :
    0<mag (w.zoom (w.fast t)) := w.stress_pos (c.pos i)

theorem Clear.center_eq (c : Clear w T) (i : t ∈ Icc (0:ℝ) T)
    (j : projection w t=0) (k : offset w t=0) :
    w.x.p (w.time t)=0 ∧ w.x.q (w.time t)=0 := by
  let z := w.zoom (w.fast t)
  have e : 0<mag z := c.stress i
  have a : Frame.rad z=0 := (mul_eq_zero.mp j).resolve_left w.slow_pos.ne'
  have b : Frame.across z=0 := (mul_eq_zero.mp k).resolve_left (Frame.positive e).ne'
  have l : Frame.side z=0 := by rw [Frame.side_eq e,b,mul_zero]
  have g := Frame.frame_sq z
  rw [a,l,zero_pow (by decide),add_zero] at g
  have h := (mul_eq_zero.mp g.symm).resolve_left (pow_ne_zero 2 e.ne')
  unfold Frame.lengthSq at h
  obtain ⟨u,v⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  have m := w.pos
  have y : w.station (w.fast t)=w.time t := by rw [← w.time_eq,w.elapsed_fast]
  have f : F w.x (w.time t)=0 := by
    have n : -F w.x (w.station (w.fast t))/w.R^3=0 := sq_eq_zero_iff.mp u
    rw [y,div_eq_zero_iff] at n
    exact neg_eq_zero.mp (n.resolve_right (by positivity))
  have q : G w.x (w.time t)=0 := by
    have n : G w.x (w.station (w.fast t))/w.R^3=0 := sq_eq_zero_iff.mp v
    rw [y,div_eq_zero_iff] at n
    exact n.resolve_right (by positivity)
  have r : 1+w.b^2≠0 := by positivity
  unfold F at f
  unfold G at q
  constructor
  · apply mul_left_cancel₀ r
    linear_combination -f - w.b*q
  · apply mul_left_cancel₀ r
    linear_combination q - w.b*f

theorem Clear.zero_iff (c : Clear w T) (i : t ∈ Icc (0:ℝ) T) :
    w.x.k (w.time t)=0 ↔ ∃ n : ℤ, w.phase t=n*(cycle/2) := by
  rw [←M_zero_iff,(c.identify i).1,Motion.m,div_eq_zero_iff,
    or_iff_left (w.motion.r_pos (c.pos i)).ne']
  change _ ↔ w.x.k (w.time t)/w.R^3=0
  rw [div_eq_zero_iff,or_iff_left (pow_ne_zero _ w.pos.ne')]

def goal (n : ℕ) : ℝ := (n+1:ℝ)*(cycle/2)

theorem Clear.pin (c : Clear w T) (i : t ∈ Icc (0:ℝ) T)
    (j : projection w t=0) (k : offset w t=0) {n : ℕ} (g : w.phase t=goal n) :
    Pin w.x (w.time t) := by
  obtain ⟨a,b⟩ := c.center_eq i j k
  refine ⟨(c.zero_iff i).mpr ⟨(n:ℤ)+1,?_⟩,a,b⟩
  push_cast
  exact g

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.projected
#print axioms ClosedSimilarity.Limits.Spiral.Far.projection_at
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.bracket
#print axioms ClosedSimilarity.Limits.Spiral.Far.signs
#print axioms ClosedSimilarity.Limits.Spiral.uniform_large
#print axioms ClosedSimilarity.Limits.Spiral.PitchRange.uniform
#print axioms ClosedSimilarity.Limits.Spiral.Clear.center_eq
#print axioms ClosedSimilarity.Limits.Spiral.Clear.zero_iff
#print axioms ClosedSimilarity.Limits.Spiral.Clear.pin
