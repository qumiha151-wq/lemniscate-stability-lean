module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Algebraic parts of the two-frequency argument. The rank input
from Ax, passage to analytic arcs and the interval bounds are external. -/
public noncomputable section
open Finset
namespace FiveQuestions.DetunedRank

theorem quartic {a c s : ℂ} (h₁ : s*(a+c-2) = 5/2)
    (h₂ : s^2*(1+a)*(1+c)=2) :
    s^2*(-8*a^2+9*a*c-8*c^2+57*(a+c)-7)=0 := by
  linear_combination (norm := ring) 25*h₂ - 8*(s*(a+c-2)+5/2)*h₁

theorem ranks {e d D R : ℕ} (ax : R + 1 ≤ D + e) (upper : D ≤ 2*d+1)
    (alternatives : (d=e ∧ R=3*e) ∨ (d=e+1 ∧ R=3*e+2)) :
    D = 2*d+1 := by omega

/-- When every basis step supplies a fresh output, the last such
step in a path forces one additional input. -/
theorem extra_input {I P : Finset ℕ} (hp : P.Nonempty)
    (hi : P ⊆ I) (fresh : ∀ j ∈ P, j+1 ∈ I) : P.card < I.card := by
  let m := P.max' hp
  have hm : m ∈ P := P.max'_mem hp
  refine card_lt_card ⟨hi,fun h => ?_⟩
  have hle : m+1 ≤ m := le_max' _ _ (h (fresh m hm))
  omega

theorem first_steps {I P : Finset ℕ} (hp : P.Nonempty)
    (hi : P ⊆ I) (initial : 0 ∈ P)
    (fresh : ∀ j ∈ P, j+1 ∈ I) (size : I.card ≤ P.card+1) :
    ∃ m, P=range (m+1) ∧ I=range (m+2) := by
  let m := P.max' hp
  have hm : m ∈ P := P.max'_mem hp
  have hne : m+1 ∉ P := by
    intro he
    have hle : m+1 ≤ m := le_max' _ _ he
    omega
  have hu : insert (m+1) P = I := by
    refine eq_of_subset_of_card_le (insert_subset (fresh m hm) hi) ?_
    rwa [card_insert_of_notMem hne]
  have hpt (k : ℕ) (hk : k ≤ m) : k ∈ P := by
    induction k with
    | zero => exact initial
    | succ k ih =>
      have he := fresh k (ih (by omega))
      rw [← hu,mem_insert] at he
      exact he.resolve_left (by omega)
  have he : P = range (m+1) := by
    ext k
    rw [mem_range]
    exact ⟨fun h => Nat.lt_succ_of_le (le_max' _ _ h), fun h => hpt k (by omega)⟩
  exact ⟨m,he,by rw [← hu,he]; exact range_add_one.symm⟩

section
variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]

/-- Distinct conjugate roots cannot have equal positive powers
when their product is algebraic and their sum is transcendental. -/
theorem unequal_powers {x y : E} {n : ℕ} (hn : 0 < n) (hx : x ≠ 0)
    (hy : y ≠ 0) (hp : IsAlgebraic K (x*y))
    (hs : Transcendental K (x+y)) : x^n ≠ y^n := by
  intro he
  have hc : IsAlgebraic K (x/y) := by
    apply IsAlgebraic.of_pow hn
    rw [div_pow,he,div_self (pow_ne_zero n hy)]
    exact isAlgebraic_one
  have he' : IsAlgebraic K (y/x) := by
    apply IsAlgebraic.of_pow hn
    rw [div_pow,he,div_self (pow_ne_zero n hy)]
    exact isAlgebraic_one
  apply hs
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rw [show (x+y)^2 = x*y*((x/y+1)+(y/x+1)) by field_simp;ring]
  exact hp.mul ((hc.add isAlgebraic_one).add (he'.add isAlgebraic_one))

theorem affine_sum {B a c : E} (hB : Transcendental K B)
    (ha : IsAlgebraic K a) (hc : IsAlgebraic K c) (hne : a ≠ 0) :
    Transcendental K (a*B+c) := by
  intro h
  have hm := h.sub hc
  rw [add_sub_cancel_right] at hm
  have hi : IsAlgebraic K a⁻¹ := IsAlgebraic.inv_iff.mpr ha
  have hh := hi.mul hm
  rw [← mul_assoc,inv_mul_cancel₀ hne,one_mul] at hh
  exact hB hh

/-- A single branch point exchanges precisely one nonempty group.
The other factors can occupy arbitrary places in the cycle. -/
theorem branch_group (σ : E ≃+* E) (G H : Finset ι) (f : ι → E) (x y : E)
    (hg : G.Nonempty) (hswap : σ x = y) (hsame : ∀ j ∈ G, f j=x)
    (hfix : ∀ j ∈ H, σ (f j)=f j)
    (hprod : (∏ j ∈ G, f j)*(∏ j ∈ H, f j)=1)
    (hp : IsAlgebraic K (x*y)) (hs : Transcendental K (x+y)) : False := by
  have hx : x^G.card*(∏ j ∈ H, f j) = 1 := by
    rw [prod_congr (s₁ := G) rfl hsame,prod_const] at hprod
    exact hprod
  have hy := congrArg σ hx
  rw [map_mul,map_pow,hswap,map_prod,prod_congr (s₁ := H) rfl hfix,map_one] at hy
  have ht : (∏ j ∈ H, f j) ≠ 0 :=
    right_ne_zero_of_mul (show x^G.card*(∏ j ∈ H, f j) ≠ 0 by rw [hx];exact one_ne_zero)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h,zero_pow (card_pos.mpr hg).ne',zero_mul] at hx
    exact zero_ne_one hx
  have hy0 : y ≠ 0 := by
    intro h
    rw [h,zero_pow (card_pos.mpr hg).ne',zero_mul] at hy
    exact zero_ne_one hy
  exact unequal_powers (card_pos.mpr hg) hx0 hy0 hp hs
    (mul_right_cancel₀ ht (hx.trans hy.symm))
end

/-- After comparing Laurent coefficients, the left side cannot
supply all three nonzero terms from the preceding column. -/
theorem three_terms {E : Type*} [Field E] (a a' b c d : E)
    (i j : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ k : ℚ, (if i=k then a else 0)+(if j=k then a' else 0)=
                     (if -1=k then b else 0)+(if 0=k then c else 0)+
                     (if 1=k then d else 0)) : False := by
  have hp : (1:ℚ) = i ∨ (1:ℚ) = j := by
    by_contra! hn
    have e := h 1
    rw [if_neg (Ne.symm hn.1),if_neg (Ne.symm hn.2)] at e
    norm_num at e
    exact hd e.symm
  have hm : (-1:ℚ) = i ∨ (-1:ℚ) = j := by
    by_contra! hn
    have e := h (-1)
    rw [if_neg (Ne.symm hn.1),if_neg (Ne.symm hn.2)] at e
    norm_num at e
    exact hb e.symm
  rcases hp with hp|hp <;> rcases hm with hm|hm <;>
    first | linarith only [hp,hm] | (have e := h 0; rw [← hp,← hm] at e; norm_num at e; exact hc e.symm)

#print axioms quartic
#print axioms ranks
#print axioms extra_input
#print axioms first_steps
#print axioms unequal_powers
#print axioms affine_sum
#print axioms branch_group
#print axioms three_terms
end FiveQuestions.DetunedRank
