module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Phase selection from a bound on a complex circle.  The common
power of the eccentricity is allowed to vanish at the center. -/
public noncomputable section
namespace FiveQuestions.CircleEdge

open Metric

/-- Apply maximum modulus to the remainder after division by the model. -/
theorem to_disk {ρ c : ℝ} {f : ℂ → ℂ} {r : ℂ}
    (hd : DiffContOnCl ℂ f (ball (0:ℂ) ρ))
    (hb : ∀ z ∈ sphere (0:ℂ) ρ, ‖f z‖ ≤ c)
    (hr : r ∈ ball (0:ℂ) ρ) :
    ‖f r‖ ≤ c :=
  Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
    (fun z hz => hb z (frontier_ball_subset_sphere hz)) (subset_closure hr)

theorem restore_factor {m : ℕ} {r g A : ℂ} (hr : r ≠ 0)
    (hg : g ≠ 0) (ha : A ≠ 0) : A * (r*g)^m ≠ 0 :=
  mul_ne_zero ha (pow_ne_zero _ (mul_ne_zero hr hg))

theorem unit_ne_zero {z : ℂ} {c : ℝ} (hc : c < 1) (hz : ‖z‖ ≤ c) :
    1+z ≠ 0 := by
  intro hh
  have h : z = -1 := by rw [add_comm] at hh; exact eq_neg_of_add_eq_zero_left hh
  rw [h,norm_neg,norm_one] at hz
  exact hc.not_ge hz

/-- A holomorphic normalized error uniformly below one on the
boundary rules out any additional zero, even for tiny radius. -/
theorem phase_test {ρ c x : ℝ} {m : ℕ} {r g A F : ℂ} {f : ℂ → ℂ}
    (hc : c < 1) (hr : r ∈ ball (0:ℂ) ρ) (hne : r ≠ 0) (hg : g ≠ 0) (hA : A ≠ 0)
    (hd : DiffContOnCl ℂ f (ball (0:ℂ) ρ))
    (hb : ∀ z ∈ sphere (0:ℂ) ρ, ‖f z‖ ≤ c)
    (hf : F = A*(r*g)^m*(1+f r)*(Real.sin x:ℂ)) :
    F = 0 ↔ ∃ k : ℤ, k * Real.pi = x := by
  have hm := mul_ne_zero (restore_factor (m:=m) hne hg hA)
    (unit_ne_zero hc (to_disk hd hb hr))
  rw [hf, mul_eq_zero, or_iff_right hm, Complex.ofReal_eq_zero, Real.sin_eq_zero_iff]

theorem simple_phase {ρ c x : ℝ} {m : ℕ} {r g A V : ℂ} {f : ℂ → ℂ}
    (hc : c < 1) (hr : r ∈ ball (0:ℂ) ρ) (hne : r ≠ 0) (hg : g ≠ 0) (hA : A ≠ 0)
    (hd : DiffContOnCl ℂ f (ball (0:ℂ) ρ))
    (hb : ∀ z ∈ sphere (0:ℂ) ρ, ‖f z‖ ≤ c)
    (hs : Real.sin x = 0) (hv : V = A*(r*g)^m*(1+f r)*(Real.cos x:ℂ)) :
    V ≠ 0 := by
  have hh : Real.cos x ≠ 0 := by
    intro he
    have heq := Real.sin_sq_add_cos_sq x
    rw [he,hs] at heq
    norm_num at heq
  rw [hv]
  exact mul_ne_zero (mul_ne_zero (restore_factor hne hg hA)
    (unit_ne_zero hc (to_disk hd hb hr))) (Complex.ofReal_ne_zero.mpr hh)

/-- The exponent difference in the two model amplitudes is two. -/
theorem order_gap (r g : ℂ) {m : ℕ} (h : 2 ≤ m) :
    (r*g)^m = (r*g)^(m-2)*r^2*g^2 := by
  calc
    _ = (r*g)^((m-2)+2) := by rw [Nat.sub_add_cancel h]
    _ = _ := by rw [pow_add,mul_pow r g 2, mul_assoc]

#print axioms to_disk
#print axioms restore_factor
#print axioms unit_ne_zero
#print axioms phase_test
#print axioms simple_phase
#print axioms order_gap
end FiveQuestions.CircleEdge
