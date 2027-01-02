module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The powers in the stress-weighted crossing estimate.
Write y for the fourth root of the stress amplitude, so all powers
in the spatial part have integer exponents. -/
public noncomputable section
open Filter
namespace FiveQuestions.WeightedTravel

theorem short_bound {y l G d w : ℝ}
    (hy : 0 < y) (hw : 1 ≤ w^2*y^4)
    (hl : 0 ≤ l) (hd : 0 ≤ d) (hg : 0 ≤ G)
    (hs : l*y^2 ≤ 1)
    (h : l*G = d*y^5 ∨ l^3*G = d*w^2*y^5) :
    d*y^7 ≤ G := by
  rcases h with h|h
  · calc
      _ = l*y^2*G := by rw [show l*y^2*G = l*G*y^2 by ring,h]; ring
      _ ≤ 1*G := mul_le_mul_of_nonneg_right hs hg
      _ = G := one_mul _
  · calc
      _ ≤ d*y^7*(w^2*y^4) := le_mul_of_one_le_right (by positivity) hw
      _ = (l*y^2)^3*G := by rw [show (l*y^2)^3*G = l^3*G*y^6 by ring,h]; ring
      _ ≤ 1^3*G := by gcongr
      _ = G := by ring

theorem first_radius {y l G d E : ℝ}
    (hg : 0 ≤ G) (he : y^4*l ≤ E) (h : l*G = d*y^5) :
    d*y^9 ≤ E*G := by
  calc
    _ = y^4*l*G := by rw [mul_assoc,h]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hg

/-- Two energy factors and one curvature factor are essential.
Using only energy gives the critical (non-absorbing) exponent. -/
theorem second_radius {y l G d w E B : ℝ}
    (hl : 0 ≤ l) (hg : 0 ≤ G)
    (he : y^4*l ≤ E) (hb : y^2*l ≤ B) (h : l^3*G = d*w^2*y^5) :
    d*w^2*y^15 ≤ E^2*B*G := by
  calc
    _ = (y^4*l)^2*(y^2*l)*G := by
      rw [show (y^4*l)^2*(y^2*l)*G = l^3*G*y^10 by ring,h]; ring
    _ ≤ _ := by gcongr

/-- Algebraic form of Young absorption with the thirtieth power. -/
theorem absorb {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 ≤ b) :
    b*x^29 ≤ a*x^30+b^30/a^29 := by
  rcases le_total b (a*x) with h|h
  · calc
      _ ≤ a*x*x^29 := by gcongr
      _ = a*x^30 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ b*(b/a)^29 := by
        have hx' : x ≤ b/a := (le_div_iff₀ ha).mpr (by rwa [mul_comm])
        gcongr
      _ = b^30/a^29 := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem dyadic {A B : ℕ → ℝ} {M : ℝ}
    (h : ∀ n, A n ≤ A (n+1)/2^91+B n)
    (hb : ∀ n, B (n+1) ≤ 2^90*B n)
    (hn : ∀ n, 0 ≤ B n) (hm : ∀ n, A n ≤ M) :
    A 0 ≤ 2*B 0 := by
  have step : ∀ n i : ℕ, A i ≤ (1/2^91:ℝ)^n*M+2*B i := by
    intro n
    induction n with
    | zero =>
      intro i
      rw [pow_zero,one_mul]
      exact (hm i).trans (le_add_of_nonneg_right (by have := hn i; positivity))
    | succ n ih =>
      intro i
      rw [pow_succ]
      linarith only [h i,ih (i+1),hb i]
  have ht : Tendsto (fun n : ℕ => (1/2^91:ℝ)^n*M+2*B 0)
      atTop (nhds (2*B 0)) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2^91) (by norm_num : (1:ℝ)/2^91 < 1)).mul_const M).add_const (2*B 0))
  exact ge_of_tendsto' ht (fun i => step i 0)

theorem final_recovery {L L₀ s D J J₀ Q C : ℝ}
    (hc : 0 ≤ C) (hs' : s ≤ 1) (hj : 0 ≤ J)
    (hk : J ≤ J₀+Q) (hd : D ≤ J₀+Q)
    (hl : L ≤ L₀+L/2+C*(J+s*J+D)) :
    L ≤ 2*L₀+6*C*(J₀+Q) := by
  linarith only [hl,mul_le_mul_of_nonneg_left hk hc,
    mul_le_mul_of_nonneg_left hd hc,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs' hj) hc]

#print axioms short_bound
#print axioms first_radius
#print axioms second_radius
#print axioms absorb
#print axioms dyadic
#print axioms final_recovery
end FiveQuestions.WeightedTravel
