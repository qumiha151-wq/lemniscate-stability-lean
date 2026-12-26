import SolitonClassification.NearMinimum.RadialCuts

/-! # Positive stress and inward signs on the full wave between cuts -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


theorem signed_positive (h : Signed σ v) (x : ℝ) : 0<mag (ice v x) := by
  rcases le_total 0 x with j|j
  · exact h.pos j
  obtain ⟨q,k⟩ := h.inlet
  have g := (k.triple j).2.1
  simp only [←flip_ice h.sq] at g
  rw [←flip_mag h.sq]
  unfold mag
  exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos g))

theorem continuous_band (a : Track Z S T f v) (b : Signed σ v) (l : ℝ) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc l ((Z n).lag (f n) T), 0<mag ((Z n).zoom (f n) x) := by
  obtain ⟨C,g⟩ := budgets (M:=cover T) (by linarith only [a.pass.cover_large])
  obtain ⟨r,_,m⟩ := a.covered g b
  have j : ∀ᶠ n in atTop, ∀ x ∈ Icc l r, 0<mag ((Z n).zoom (f n) x) := by
    apply on_intervals tendsto_const_nhds tendsto_const_nhds
    intro φ i t _ y _ h
    exact ((mag_c.tendsto _).comp ((a.sub i).zoom h)).eventually_const_lt (signed_positive b t)
  filter_upwards [j,m] with n u w x k
  rcases le_total x r with p|p
  · exact u x ⟨k.1,p⟩
  exact (w x ⟨p,k.2⟩).1.pos

theorem frequent_positive (a : Before Z S f v u w) (b : Track Z S T f v)
    (c : Signed σ v) (h : w≠Spiral.axis) :
    ∃ᶠ n in atTop, ∀ t ∈ Icc (u n) T, 0<mag ((Z n).z t) := by
  obtain ⟨l,m⟩ := a.finite_past h
  refine (m.and_eventually (continuous_band b c l)).mono ?_
  intro n g t j
  have p : Monotone ((Z n).lag (f n)) :=
    fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (Z n).pos_sq.le
  have k := g.2 _ ⟨g.1.trans (p j.1),p j.2⟩
  rwa [Layer.zoom_lag] at k

end Radial

end

/-! ## The actual half wave has strictly positive stress from the selected cut -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem positive :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (u n) Ray.center, 0<mag (sample (P n) e t) := by
  obtain ⟨w,a,h⟩ := d.limit
  have m : w≠Spiral.axis := by
    intro l
    have k := (inlet_data a).1
    simp [Excess.flip,l,Spiral.axis] at k
  by_contra! z
  obtain ⟨φ,b,j⟩ := frequently_iff_seq_forall.mp z
  let g := d.sub b
  have r := g.toSide.before (g.between.mono fun _ c => c.2) g.approach (h.comp b)
  obtain ⟨n,k⟩ := (frequent_positive r g.last.track g.last.sign m).exists
  obtain ⟨t,l,i⟩ := j n
  exact (k t l).not_ge i

theorem direction :
    ∀ᶠ n in atTop, 0<σ*(sample (P n) e (u n)) 0 ∧ 0<σ*(sample (P n) e (u n)) 1 := by
  obtain ⟨w,a,h⟩ := d.limit
  have k := inlet_data a
  exact (((tendsto_pi_nhds.mp h) 0).const_mul σ).eventually_const_lt k.1 |>.and
    ((((tendsto_pi_nhds.mp h) 1).const_mul σ).eventually_const_lt k.2.1)

end Selected
end Radial

end

/-! ## Conversion to the two inward oscillator quadrants -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


theorem weight_eq (p : Profile) (i : e^2=1) (t : ℝ) :
    (chart p e i).weight t=p.slow.w (parameter e t)/D^2 := by
  have a : ‖raw p e t‖=1 := by rw [raw,norm_neg,p.slow.unit]
  rw [←layer_norm _ _ a,scaled_stress,norm_div,norm_neg,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem strength (p : Profile) (i : e^2=1) (h : 0<mag (sample p e t)) :
    0<p.slow.w (parameter e t) := by
  have g : 0<(chart p e i).weight t := mul_pos (chart p e i).pos_sq h
  rw [weight_eq] at g
  rwa [lt_div_iff₀ (sq_pos_of_pos D_pos),zero_mul] at g

theorem quadrant (p : Profile) (i : e^2=1) (a : 0<σ*sample p e t 0)
    (b : 0<σ*sample p e t 1) (c : 0<p.slow.w (parameter e t)) :
    0<σ*e*p.slow.m (parameter e t) ∧ 0<σ*p.slow.v (parameter e t) := by
  let s := p.arcAt (parameter e t)
  change 0<σ*(e*Excess.unit p*p.c.k s) at a
  change 0<σ*((e*Excess.unit p)^2*p.c.v s) at b
  rw [mul_pow,i,one_mul] at b
  have l := unit_pos p
  have j : 0<σ*e*p.c.k s :=
    pos_of_mul_pos_left (by rw [show σ*e*p.c.k s*Excess.unit p=σ*(e*Excess.unit p*p.c.k s) by ring];exact a) l.le
  have m : 0<σ*p.c.v s :=
    pos_of_mul_pos_left (by rw [show σ*p.c.v s*Excess.unit p^2=σ*(Excess.unit p^2*p.c.v s) by ring];exact b) (sq_nonneg (Excess.unit p))
  change 0<σ*e*(p.c.k s/p.A/p.slow.r _) ∧ 0<σ*(p.c.v s/p.A^2/p.slow.w _)
  simp only [←mul_div_assoc]
  exact ⟨div_pos (div_pos j p.Ap) (p.slow.r_pos c),div_pos (div_pos m (sq_pos_of_pos p.Ap)) c⟩

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem slow :
    ∀ᶠ n in atTop, u n<Ray.center ∧
      0<σ*e*(P n).slow.m (parameter e (u n)) ∧ 0<σ*(P n).slow.v (parameter e (u n)) ∧
      ∀ t ∈ Icc (u n) Ray.center, 0<(P n).slow.w (parameter e t) := by
  filter_upwards [d.positive,d.direction,
    d.approach.eventually_lt_const (Ray.left_pos.trans Ray.left_center)] with n k b a
  have m := quadrant _ i b.1 b.2 (strength _ i (k _ (left_mem_Icc.mpr a.le)))
  exact ⟨a,m.1,m.2,fun t j => strength _ i (k t j)⟩

end Selected
end Radial

end

/-! ## A single nonvanishing wave with signed inward endpoint data -/

section
open Excess Spiral
namespace Wave

variable {Z : Motion} {a b s t x σ τ ε : ℝ}

structure Regular (Z : Motion) (a b σ τ : ℝ) : Prop where
  left : a<0
  right : 0<b
  pos : ∀ t ∈ Icc a b, 0<Z.w t
  first : σ^2=1
  last : τ^2=1
  start : 0<σ*Z.m a
  slope : 0<σ*Z.v a
  stop : 0< -τ*Z.m b
  exit : 0<τ*Z.v b

theorem Regular.ordered (h : Regular Z a b σ τ) : a<b := h.left.trans h.right

end Wave

open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {j : ℕ → ℝ}

theorem wave (d : Selected P Y W y (e:=1) (by norm_num) f v σ q u)
    (l : Selected P Y W y (e:= -1) (by norm_num) r w τ q j) :
    ∀ᶠ n in atTop, Wave.Regular (P n).slow (parameter 1 (u n)) (parameter (-1) (j n)) σ τ := by
  filter_upwards [d.slow,l.slow] with n a b
  have g : parameter 1 (u n)<0 := by
    rw [parameter,one_mul,←center_eq]
    exact sub_neg.mpr (mul_lt_mul_of_pos_left a.1 D_pos)
  have h : 0<parameter (-1) (j n) := by
    rw [parameter,neg_one_mul,neg_pos,←center_eq]
    exact sub_neg.mpr (mul_lt_mul_of_pos_left b.1 D_pos)
  refine ⟨g,h,?_,d.last.sign.sq,l.last.sign.sq,by simpa using a.2.1,a.2.2.1,
    by simpa using b.2.1,b.2.2.1⟩
  intro t k
  have c (e : ℝ) : Continuous (parameter e) := by unfold parameter;fun_prop
  rcases le_total t 0 with m|m
  · obtain ⟨s,z,rfl⟩ := intermediate_value_Icc a.1.le (c 1).continuousOn
      (show t∈Icc (parameter 1 (u n)) (parameter 1 Ray.center) by rw [center_param];exact ⟨k.1,m⟩)
    exact a.2.2.2 s z
  obtain ⟨s,z,rfl⟩ := intermediate_value_Icc' b.1.le (c (-1)).continuousOn
    (show t∈Icc (parameter (-1) Ray.center) (parameter (-1) (j n)) by
      rw [center_param];exact ⟨m,k.2⟩)
  exact b.2.2.2 s z

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.frequent_positive
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.positive
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.direction
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.slow
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.wave
