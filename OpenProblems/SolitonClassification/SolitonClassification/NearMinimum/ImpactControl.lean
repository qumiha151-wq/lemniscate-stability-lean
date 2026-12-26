import SolitonClassification.NearMinimum.StressPhaseBounds

/-! # A bounded corrected impact on the entire inverse interval -/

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

open Spiral.Frame
variable {l : Launch} {σ t a b x y T M H C D : ℝ} {F : ℝ → ℝ} {v : Vector4}



variable {S K L U R Z : ℝ}

theorem drift_travel (u : 1≤a) (v : a≤x) (s : 0≤S) (k : 0≤K)
    (d : ∀ y∈Icc a x, ∃ z, HasDerivAt F z y ∧ |z|≤S+K/y^2) :
    |F x-F a|≤S*x+K := by
  let g : ℝ → ℝ := fun t => S*t-K/t
  have gd (y : ℝ) (i : y∈Icc a x) : HasDerivAt g (S+K/y^2) y := by
    have p : 0<y := zero_lt_one.trans_le (u.trans i.1)
    apply (((hasDerivAt_id' y).const_mul S).sub
      ((hasDerivAt_const y K).div (hasDerivAt_id' y) p.ne')).congr_deriv
    ring
  have e : |F x-F a|≤g x-g a := by
    apply abs_le.mpr
    constructor
    · have w := Ray.rises (f:=fun t => F t+g t) v (by
        intro y i
        obtain ⟨z,f,l⟩ := d y i
        exact ⟨_,f.add (gd y i),by linarith only [(abs_le.mp l).1]⟩)
      linarith only [w]
    have w := Ray.falls (f:=fun t => F t-g t) v (by
      intro y i
      obtain ⟨z,f,l⟩ := d y i
      exact ⟨_,f.sub (gd y i),sub_nonpos.mpr (abs_le.mp l).2⟩)
    linarith only [w]
  have m := zero_le_one.trans u
  refine e.trans ?_
  unfold g
  linarith only [div_le_self k u,mul_nonneg s m,div_nonneg k (m.trans v)]

end Cubic

end

/-! ## The rotation rate in units of the dilational drive -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {l : Launch} {σ t a b x y T M H C D : ℝ} {F : ℝ → ℝ}



variable {S K L U R Z : ℝ}

namespace Prepared
variable (v : Prepared D l a F)
include v

theorem four : l.k^2≤4*l.drive := by
  have i : 1/4≤l.a*l.P := by
    linarith only [mul_le_mul v.real v.power (by norm_num) (by linarith only [v.real])]
  unfold Launch.drive
  linarith only [mul_le_mul_of_nonneg_right i (sq_nonneg l.k)]

theorem drive : 0≤l.drive := by linarith only [v.four,sq_nonneg l.k]

theorem root_rate (c : Clear M H l x) : |l.k| *root (l.curve x)≤2*M := by
  apply le_of_sq_le_sq _ (by linarith only [c.size])
  rw [mul_pow,sq_abs,root_sq]
  have i := mul_le_mul_of_nonneg_right v.four c.band.pos.le
  have j := (abs_le.mp c.band.stress).2
  nlinarith only [i,j,c.size,sq_nonneg (M-1)]

theorem drift_bound (c : Clear M H l x) :
    |l.drive*(l.b/l.a)*drift (l.curve x)|≤l.drive*(4*M*D) := by
  have p := positive c.band.pos
  have u : 0<l.a := by linarith only [v.real]
  have y : |Frame.shape (l.curve x)^2/2|≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linarith only [osc c.band.pos,sq_nonneg (Frame.slope (l.curve x))]
  have w := mul_le_mul (v.root_rate c) v.pitch (abs_nonneg _) (by linarith only [c.size])
  have b : |l.b/l.a| *root (l.curve x)≤4*M*D := by
    rw [abs_div,abs_of_pos u,div_mul_eq_mul_div,div_le_iff₀ u,Launch.b,abs_mul]
    have g := v.size
    have m : 0<M := by linarith only [c.size]
    linarith only [w,mul_le_mul_of_nonneg_left v.real (mul_nonneg m.le g.le)]
  rw [abs_mul,abs_mul,abs_of_nonneg v.drive,drift,abs_mul,abs_of_pos p,
    mul_assoc,←mul_assoc |l.b/l.a|]
  apply mul_le_mul_of_nonneg_left _ v.drive
  exact (mul_le_mul b y (abs_nonneg _) (mul_nonneg (abs_nonneg _) p.le |>.trans b)).trans_eq
    (mul_one _)

end Prepared
end Cubic

end

/-! ## A uniform bound for the accumulated change of corrected impact -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {l : Launch} {σ t a b x y T M H C D : ℝ} {F : ℝ → ℝ} {v : Vector4}



variable {S K L U R Z : ℝ}

namespace Stretch
variable (h : Stretch M H l σ a b F)
include h

theorem offset_rate (p : Prepared D l a F) (g : Budget M C) (i : x∈Icc a b) :
    ∃ z, HasDerivAt (fun t => Jc l.drive (l.curve t)) z x ∧
      |z|≤l.drive*(4*M*D)+C*H^2/x^2 := by
  have c := h.clear x i
  obtain ⟨z,f,k⟩ := g.J_rate h.driven_eq c.band
  have r : 0<x := zero_lt_one.trans_le (h.late.trans i.1)
  have j := c.band.pos
  have u : C/mag (l.curve x)^2≤C*H^2/x^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc C]
    rw [←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.le c.linear _) g.pos.le
  refine ⟨z,f,?_⟩
  linarith only [abs_sub_abs_le_abs_sub z (l.drive*(l.b/l.a)*drift (l.curve x)),k.trans u,p.drift_bound c]

theorem offset_change (p : Prepared D l a F) (g : Budget M C) (i : x∈Icc a b) :
    |Jc l.drive (l.curve x)-Jc l.drive (l.curve a)|≤H*M*(4*M*D)+C*H^2 := by
  have m : 0<M := by linarith only [h.size]
  have d := p.size
  have j := p.drive
  have q := g.pos
  have k := drift_travel (F:=fun t => Jc l.drive (l.curve t)) (S:=l.drive*(4*M*D))
    (K:=C*H^2) h.late i.1 (by positivity) (by positivity)
    fun _ z => h.offset_rate p g (Icc_subset_Icc_right i.2 z)
  have c := h.clear x i
  have r : l.drive*x≤H*M := by
    linarith only [mul_le_mul_of_nonneg_left c.linear j,
      mul_le_mul_of_nonneg_left (abs_le.mp c.band.stress).2 h.pos.le]
  refine k.trans (add_le_add_left ?_ _)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right r (by positivity)

end Stretch
end Cubic

end

/-! ## The corrected impact stays bounded throughout the regular interval -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {l : Launch} {σ t a b x y T M H C D : ℝ} {F : ℝ → ℝ} {v : Vector4}



variable {S K L U R Z : ℝ}

def impulseLimit (M H C D : ℝ) := H*M*(4*M*D)+C*H^2+(C+D*M)

namespace Stretch
variable (h : Stretch M H l σ a b F)
include h

theorem offset_start (p : Prepared D l a F) (g : Budget M C) :
    |Jc l.drive (l.curve a)|≤C+D*M := by
  have c := h.clear a (left_mem_Icc.mpr h.order)
  have m : 0<M := by linarith only [h.size]
  have j : 1≤mag (l.curve a) := by linarith only [c.large,h.size]
  have k := (g.jumpJ c.band).trans (div_le_self g.pos.le j)
  have r := (le_self_pow₀ c.one (by decide : 3≠0)).trans p.start
  have u := (force_bounds m.le c.band.pos c.band.sq).2.2.1
  have i : |impact (l.curve a)|≤D*M := by
    rw [impact,abs_mul,abs_of_pos (positive c.band.pos)]
    exact mul_le_mul r u (abs_nonneg _) p.size.le
  linarith only [k,i,abs_sub_abs_le_abs_sub (Jc l.drive (l.curve a)) (impact (l.curve a))]

theorem offset_global (p : Prepared D l a F) (g : Budget M C) (i : x∈Icc a b) :
    |Jc l.drive (l.curve x)|≤ impulseLimit M H C D := by
  unfold impulseLimit
  linarith only [h.offset_start p g,h.offset_change p g i,
    abs_sub_abs_le_abs_sub (Jc l.drive (l.curve x)) (Jc l.drive (l.curve a))]

end Stretch
end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.drift_travel
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Prepared.drift_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Stretch.offset_rate
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Stretch.offset_change
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Stretch.offset_global
