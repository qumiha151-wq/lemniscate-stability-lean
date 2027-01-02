module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! The critical stress weight and the terminal-scale tests. -/
public noncomputable section
namespace FiveQuestions.Terminal

theorem primitive (r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y / Real.sqrt (y^4+r^2))
      (-(1/Real.sqrt (x^4+r^2) - 2*r^2/(Real.sqrt (x^4+r^2))^3)) x := by
  have hp : 0 < x^4+r^2 := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have h : HasDerivAt (fun y : ℝ => y^4+r^2) (4*x^3) x := by
    simpa using ((hasDerivAt_id' x).pow 4).add_const (r^2)
  convert (hasDerivAt_id' x).fun_div (h.sqrt hp.ne') hs.ne' using 1
  <;> first | rfl | (field_simp; nlinarith only [Real.sq_sqrt hp.le])

theorem density {X e p r : ℝ} (hr : 0 < r) (hx : 0 < X)
    (hs : r^2 = X+p^2) :
    e/r + e*p*(p/(X*r)) = e*r/X := by
  field_simp
  nlinarith only [congrArg (e * ·) hs]

theorem remainder {r u p e : ℝ} (hr : 0 ≤ r) (hu : 0 < u) (hp : 0 ≤ p)
    (he : 0 ≤ e) (he' : e ≤ u) (h : r^2 = u^2+p^2) :
    0 ≤ e*(r-p)/u^2 ∧ e*(r-p)/u^2 ≤ 1 := by
  have ha : p ≤ r := by nlinarith
  have hb : r-p ≤ u := by nlinarith
  constructor
  · exact div_nonneg (mul_nonneg he (sub_nonneg.mpr ha)) (sq_nonneg u)
  · apply (div_le_iff₀ (by positivity : 0 < u^2)).mpr
    rw [one_mul, sq]
    gcongr

theorem gain {D A Q J : ℝ} (h : D = A-J-Q) (hj : 0 ≤ J) :
    D ≤ A-Q := by linarith

theorem dyadic {u : ℕ → ℝ} {A C : ℝ} (ha : 0 ≤ A)
    (hc : 0 ≤ C) (h : u 0 ≤ C)
    (hs : ∀ i : ℕ, u (i+1) ≤ u i/2+A*(i+1)) (n : ℕ) :
    u n ≤ C + 2*A*n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    push_cast
    have hn : (0:ℝ) ≤ n := by positivity
    nlinarith [hs n]

theorem coefficient {P γ a z I : ℝ}
    (h : P^2*γ = 8*Real.pi) (hp : 0 < P)
    (hq : P/4*I = 2*Real.pi*a*z) :
    I = a*γ*P*z := by
  apply mul_left_cancel₀ hp.ne'
  linear_combination 4*hq - a*z*h

theorem terminal_reading {A e I D J b : ℝ}
    (hD : D = e*(A-b)) (hJ : J = e*b)
    (hI : I = D+J-3/2*Real.pi) :
    I = A*e - 3/2*Real.pi := by
  rw [hI,hD,hJ]
  ring

theorem sharp_weight {a b c X Y Z : ℝ} (hx : X ≤ a/4) (hy : b*Y ≤ a/4)
    (hz : Z ≤ X+b*Y+c) (h : a ≤ Z) :
    a ≤ 2*c := by linarith

theorem universal_coefficient {g b : ℝ} (hg : 0 < g)
    (h : ∀ ε : ℝ, 0 < ε → 1 ≤ b*g+ε) :
    1/g ≤ b := by
  apply (div_le_iff₀ hg).mpr
  by_contra! h'
  have hh := h ((1-b*g)/2) (by linarith)
  linarith

#print axioms primitive
#print axioms density
#print axioms remainder
#print axioms gain
#print axioms dyadic
#print axioms coefficient
#print axioms terminal_reading
#print axioms sharp_weight
#print axioms universal_coefficient
end FiveQuestions.Terminal
