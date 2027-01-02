module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Parts of the critical stress estimate in Average.zh.md.
The periodic correction H below is the periodic part of a second
primitive. Its centred second difference gives the double box mean. -/
public noncomputable section
open Finset
namespace FiveQuestions.Average

def mean (H : ℝ → ℝ) (x c b : ℝ) : ℝ :=
  c + (H (x+b) - 2*H x + H (x-b)) / b^2

theorem period_value {H : ℝ → ℝ} {x b : ℝ} (c : ℝ)
    (hp : H (x+b) = H x) (hn : H (x-b) = H x) :
    mean H x c b = c := by
  unfold mean
  rw [hp,hn,show H x - 2*H x + H x = 0 by ring,zero_div,add_zero]

theorem period_flat {H : ℝ → ℝ} {x b d : ℝ} (c : ℝ)
    (hb : 0 < b) (hp : H (x+b) = H x) (hn : H (x-b) = H x)
    (dp : HasDerivAt H d (x+b)) (dn : HasDerivAt H d (x-b)) :
    HasDerivAt (mean H x c) 0 b := by
  have p : HasDerivAt (fun t => H (x+t)) d b := by
    have q := dp.comp b ((hasDerivAt_id' b).const_add x)
    simp only [mul_one] at q
    exact q
  have n : HasDerivAt (fun t => H (x-t)) (-d) b := by
    have q := dn.comp b ((hasDerivAt_id' b).const_sub x)
    simp only [mul_neg_one] at q
    exact q
  have u := ((((p.sub_const (2*H x)).add n).div
    ((hasDerivAt_id' b).pow 2) (show b^2 ≠ 0 by positivity)).const_add c)
  simp only [Pi.add_apply,Pi.div_apply,Pi.pow_apply,hp,hn,show H x - 2*H x + H x = 0 by ring,
    add_neg_cancel,zero_mul,sub_zero,zero_div] at u
  exact u

theorem supported_weights {ι : Type*} (s : Finset ι)
    (w V : ι → ℝ) {c : ℝ} (hc : c ≤ 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, c ≤ V i)
    (hs : ∑ i ∈ s, w i ≤ 1) :
    c ≤ 1 - ∑ i ∈ s, w i * (1 - V i) := by
  have b : ∑ i ∈ s, w i * (1-V i) ≤ ∑ i ∈ s, w i * (1-c) := by
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (by linarith [hv i hi]) (hw i hi)
  rw [← sum_mul] at b
  linarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hc)]

theorem first_variation {ι : Type*} (s : Finset ι)
    (w w' : ι → ℝ) (v γ : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hd : ∑ i ∈ s, w' i = 0) :
    v - ∑ i ∈ s, (w' i*(1-γ)+w i*γ*v+v*(w i*(1-γ))) = 0 := by
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, hw, hd]
  ring

theorem separate_belts {A S l r : ℝ} (ha : 0 < A)
    (hs : 10*A < S) (hl : 0 < l) (hr : 2*r ≤ l) :
    (S+A)*r < (S-2*A)*l := by
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ S+A by linarith)]

theorem overlap {ι : Type*} (s : Finset ι)
    (cost : ι → ℝ) {b D : ℝ}
    (h : ∀ i ∈ s, b ≤ cost i) (hd : ∑ i ∈ s, cost i ≤ 2*D) :
    (s.card:ℝ)*b ≤ 2*D := by
  have hh : ∑ _i ∈ s, b ≤ ∑ i ∈ s, cost i := sum_le_sum h
  simpa using hh.trans hd

theorem flux (K K' K'' k p f v H : ℝ) :
    K*(-f^2+(f-k^3/2)*f-k*H) -
      (K'*(p*f-k*v)+K*((f-k^3/2)*f-k*H)) -
      (K''*k*f+K'*p*f+K'*k*v)
    = -K*f^2-2*K'*p*f-K''*k*f := by ring

theorem edge_square {d F p s : ℝ} (hd : 0 < d) (hs : s^2 = 1) :
    -d*F^2-2*s*p*F ≤ p^2/d := by
  apply (le_div_iff₀ hd).mpr
  nlinarith only [sq_nonneg (d*F+s*p),congrArg (· * p^2) hs]

theorem split_point {a b D t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : t*a^2*b^3 ≤ D) :
    t/(1/(a*b)) ≤ D/(a*b^2) := by
  field_simp
  nlinarith only [h]

theorem far_edge {a b D m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < D) (hm : b^2*m^2 = a) :
    a^2 * Real.log (D/(a*b^2)) ≤ D*m^2 := by
  have ht := Real.log_le_sub_one_of_pos (show 0 < D/(a*b^2) by positivity)
  calc
    _ ≤ a^2*(D/(a*b^2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
    _ = D*m^2 := by
       field_simp
       exact hm.symm

theorem short_time {M c L G b : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hm : c*M ≤ L+G+b) (hb : b^2 ≤ M*G) :
    c^2*M ≤ 2*c*(L+G)+G := by
  have h : 2*c*b ≤ c^2*M+G := by
    apply le_of_mul_le_mul_left _ hM
    nlinarith only [sq_nonneg (c*M-b),hb]
  nlinarith only [h,mul_le_mul_of_nonneg_left hm hc.le]

#print axioms period_value
#print axioms period_flat
#print axioms supported_weights
#print axioms first_variation
#print axioms separate_belts
#print axioms overlap
#print axioms flux
#print axioms edge_square
#print axioms split_point
#print axioms far_edge
#print axioms short_time
end FiveQuestions.Average
