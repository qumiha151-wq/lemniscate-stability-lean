import SolitonClassification.Remainders.ClosedPeriodBounds

/-! # Lower bounds for the linear and cubic elliptic integrals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}

theorem lower_integral {f g : ℝ → ℝ} (c : Continuous f) (l : a≤b)
    (h : ∀ x∈Icc a b, ∃ v, HasDerivAt g v x ∧ v≤f x) :
    g b-g a≤∫ x in a..b,f x := by
  let F (x : ℝ) := (∫ y in a..x, f y)-g x
  have k (x : ℝ) (i : x∈Icc a b) : ∃ w, HasDerivAt F w x ∧ 0≤w := by
    obtain ⟨v,d,r⟩ := h x i
    exact ⟨_,(intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable a x)
      (c.stronglyMeasurableAtFilter ..) c.continuousAt).sub d,sub_nonneg.mpr r⟩
  have m : MonotoneOn F (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x i => (k x i).choose_spec.1.continuousAt.continuousWithinAt)
      (fun x i => (k x (interior_subset i)).choose_spec.1.differentiableAt.differentiableWithinAt)
      ?_
    intro x i
    obtain ⟨w,d,r⟩ := k x (interior_subset i)
    rwa [d.deriv]
  have v := m (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l
  rw [show F a=0-g a by simp [F]] at v
  unfold F at v
  linarith only [v]

theorem quarter_cosine (j : x∈Icc 0 (π/2)) : 0≤cos x :=
  Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [j.1,pi_pos],j.2⟩

theorem cosine_minor (v x : ℝ) : cos x≤amplitude v x := by
  nlinarith only [ellipse_sq v x,ell_nn v x,mul_nonneg (sq_nonneg v) (sq_nonneg (sin x))]

theorem cube_minor (v : ℝ) (j : x∈Icc 0 (π/2)) :
    cos x+3*(v^2/2-1/3)*sin x^2*cos x≤amplitude v x^3 := by
  have q := mul_nonneg (sq_nonneg (amplitude v x-cos x))
    (add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (ell_nn v x)) (quarter_cosine j))
  linear_combination q/2-3/2*cos x*(ellipse_sq v x)-cos x*(sin_sq_add_cos_sq x)

theorem cubic_gain (v : ℝ) : 4/3+v^2≤2*ideal v 3 (π/2) := by
  have a : 0≤π/2 := by positivity
  have m := lower_integral (g:=fun x => sin x+(v^2/2-1/3)*sin x^3)
    (f:=fun x => amplitude v x^3) ((ell_cont v).pow _) a (fun x i =>
      ⟨_,((Real.hasDerivAt_sin x).add (((Real.hasDerivAt_sin x).pow 3).const_mul
        (v^2/2-1/3))).congr_deriv (by norm_num;ring),cube_minor v i⟩)
  rw [sin_pi_div_two,sin_zero] at m
  unfold ideal
  linarith only [m]

end

/-! ## A regularized reciprocal bound on the outer quarter -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}

def tailWidth (t x : ℝ) := 2*(π/2-x)+t

theorem tail_positive (a : 0<t) (j : x≤π/2) : 0<tailWidth t x := by
  unfold tailWidth
  linarith only [a,j]

theorem tail_gain (a : 0<t) (j : x∈Icc (π/4) (π/2)) :
    cos x+(t^2/9)/tailWidth t x≤amplitude t x := by
  have h : x ∈ Icc 0 (π/2) := ⟨by linarith only [j.1,pi_pos],j.2⟩
  have u : 1/3≤sin x := by linarith only [half_sin h.1 h.2,j.1,pi_gt_three]
  have e := Real.sin_le (sub_nonneg.mpr j.2)
  rw [sin_pi_div_two_sub] at e
  have w : amplitude t x+cos x≤tailWidth t x := by
    have r := ell_upper t x
    rw [abs_of_nonneg (quarter_cosine h),abs_of_pos a] at r
    unfold tailWidth
    linarith only [r,e]
  rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ (tail_positive a j.2)]
  have k : 1/9≤sin x^2 := by nlinarith only [u]
  linarith only [mul_le_mul_of_nonneg_left w (sub_nonneg.mpr (cosine_minor t x)),
    ellipse_sq t x,mul_le_mul_of_nonneg_left k (sq_nonneg t)]

theorem log_width (a : 0<t) :
    log (2/t)≤2*(log (π/2+t)-log t) := by
  have p : 0<π/2+t := by positivity
  rw [Real.log_div (by norm_num) a.ne']
  have q : 2*t≤(π/2+t)^2 := by nlinarith only [a,pi_gt_three,sq_nonneg t,mul_pos pi_pos a]
  have k := Real.log_le_log (by positivity) q
  rw [Real.log_mul (by norm_num) a.ne'] at k
  rw [Real.log_pow] at k
  push_cast at k
  linarith only [k]

end

/-! ## Integrate the logarithmic correction including offset zero -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}

/-- At zero Lean's real logarithm and division conventions give the continuous value. -/
def logTerm (t : ℝ) := t^2*log (2/t)

@[simp] theorem logTerm_zero : logTerm 0=0 := by simp [logTerm]

theorem logarithmic_gain (a : 0≤t) :
    2+logTerm t/18≤2*ideal t 1 (π/2) := by
  have h (x : ℝ) (j : 0≤x) : sin x≤∫ y in (0:ℝ)..x,amplitude t y := by
    have u := lower_integral (g:=Real.sin) (ell_cont t) j
      (fun y _ => ⟨_,Real.hasDerivAt_sin y,cosine_minor t y⟩)
    rwa [sin_zero,sub_zero] at u
  unfold ideal
  simp only [pow_one]
  rcases a.eq_or_lt with rfl|a
  · have u := h (π/2) (by positivity)
    rw [sin_pi_div_two] at u
    rw [logTerm_zero]
    linarith only [u]
  let F (x : ℝ) := sin x-t^2/18*log (tailWidth t x)
  have d (x : ℝ) (j : x∈Icc (π/4) (π/2)) :
      HasDerivAt F (cos x+(t^2/9)/tailWidth t x) x := by
    have z : HasDerivAt (tailWidth t) (-2) x := by
      apply ((((hasDerivAt_id' x).const_sub (π/2)).const_mul 2).add_const t).congr_deriv
      norm_num
    apply ((Real.hasDerivAt_sin x).sub
      ((z.log (tail_positive a j.2).ne').const_mul (t^2/18))).congr_deriv
    ring
  have r := lower_integral (g:=F) (ell_cont t) (by linarith only [pi_pos] : π/4≤π/2)
    (fun x j => ⟨_,d x j,tail_gain a j⟩)
  unfold F at r
  rw [show tailWidth t (π/2)=t by unfold tailWidth;ring,
    show tailWidth t (π/4)=π/2+t by unfold tailWidth;ring,sin_pi_div_two] at r
  rw [←intervalIntegral.integral_add_adjacent_intervals
    ((ell_cont t).intervalIntegrable _ (π/4)) ((ell_cont t).intervalIntegrable _ _)]
  unfold logTerm
  linarith only [r,h (π/4) (by positivity),mul_le_mul_of_nonneg_left (log_width a) (sq_nonneg t)]

theorem even_ideal (v : ℝ) (n : ℕ) : ideal |v| n (π/2)=ideal v n (π/2) := by
  simp only [ideal,ell_abs]

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.cubic_gain
#print axioms ClosedSimilarity.Limits.Remainders.tail_gain
#print axioms ClosedSimilarity.Limits.Remainders.log_width
#print axioms ClosedSimilarity.Limits.Remainders.logTerm_zero
#print axioms ClosedSimilarity.Limits.Remainders.logarithmic_gain
