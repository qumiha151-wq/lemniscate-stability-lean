import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A periodic orbit cannot cross a separating graph only in one direction.
The existence and regularity of the invariant disks are analytic inputs.
The moment statements give the coefficient comparison and the passage
from a tangent-line bound to mixtures.
-/

noncomputable section
namespace FiveQuestions.Disks

def OneWay (d : ℕ → ℝ) (n : ℕ) :=
   ∀ k < n, 0 ≤ d k → 0 ≤ d (k+1)

theorem forward {d : ℕ → ℝ} {n : ℕ} (H : OneWay d n)
    {i j : ℕ} (di : 0 ≤ d i) (hij : i ≤ j) (hj : j ≤ n) : 0 ≤ d j := by
  induction j, hij using Nat.le_induction with
  | base => exact di
  | succ j _ ih =>
    exact H j hj (ih (Nat.le_of_succ_le hj))

theorem no_crossing {d : ℕ → ℝ} {n : ℕ}
    (h : OneWay d n ∨ OneWay (fun i => -d i) n)
    (h0 : d 0 < 0) (hn : d n = d 0) {m : ℕ} (hm : m ≤ n) :
    d m ≤ 0 := by
  rcases h with hp | hn'
  · by_contra! he
    have ht := forward hp he.le hm le_rfl
    linarith
  · exact neg_nonneg.mp (forward hn' (neg_nonneg.mpr h0.le) (Nat.zero_le m) hm)

theorem height_step {E h u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : h ≤ E) :
    0 ≤ u*(E-h)+v := add_nonneg (mul_nonneg hu (sub_nonneg.mpr he)) hv

theorem frozen {E : ℕ → ℝ} {n m : ℕ} {η : ℝ}
    (hm : m ≤ n) (hn : E n = E 0)
    (sheets : ∀ e : ℝ, E 0 + η < e → e < E m - η →
      ∃ h : ℕ → ℝ, h n = h 0 ∧ (∀ k ≤ n, e-η ≤ h k ∧ h k ≤ e+η) ∧
      (OneWay (fun k => E k - h k) n ∨ OneWay (fun k => -(E k - h k)) n)) :
    E m - E 0 ≤ 2*η := by
  by_contra! he
  obtain ⟨h,hc,hb,hd⟩ := sheets ((E 0+E m)/2) (by linarith) (by linarith)
  have h0 : E 0 - h 0 < 0 := by linarith [(hb 0 (Nat.zero_le _)).1]
  have hz : E n - h n = E 0 - h 0 := by rw [hn,hc]
  have ha := no_crossing (d:=fun k => E k - h k) hd h0 hz hm
  linarith [(hb m hm).2]

theorem gram (x y p q : ℝ) :
    (p^2+q^2-x^2-y^2)^2 + 4*(x*p+y*q)^2 + 4*(x*q-y*p)^2 =
    (p^2+q^2+x^2+y^2)^2 := by ring

theorem moment_ratio (k a b : ℝ)
    (h : 3*a = (4*k-3)*b) :
    3 * (a*(1/2-2*k)*(1/2-2*k-1)) =
      (4*(k+1)-3) * (b*(3/2-2*k)*(3/2-2*k-1)) := by
  linear_combination (1/2-2*k)*(1/2-2*k-1) * h

open Finset

theorem covariance {ι : Type} (s : Finset ι) (w u v : ι → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ w i)
    (ord : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (u i-u j)*(v i-v j)) :
    (∑ i ∈ s, w i*u i)*(∑ i ∈ s, w i*v i) ≤
      (∑ i ∈ s, w i)*(∑ i ∈ s, w i*u i*v i) := by
  have h : (∑ i ∈ s, ∑ j ∈ s,
        ((w i*u i)*(w j*v j) + (w i*v i)*(w j*u j))) ≤
      ∑ i ∈ s, ∑ j ∈ s,
        ((w i*u i*v i)*w j + w i*(w j*u j*v j)) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    nlinarith only [mul_nonneg (mul_nonneg (pos i hi) (pos j hj)) (ord i hi j hj)]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  linarith

theorem mixtures {ι : Type} (s : Finset ι) (w F G : ι → ℝ)
    {f g a : ℝ} (pos : ∀ i ∈ s, 0 ≤ w i) (prob : ∑ i ∈ s, w i = 1)
    (hg : 0 ≤ g) (avg : ∑ i ∈ s, w i*G i = g)
    (tangent : ∀ i ∈ s, F i ≤ f+a*(G i-g)) :
    (∑ i ∈ s, w i*F i)*(∑ i ∈ s, w i*G i) ≤ f*g := by
  rw [avg]
  refine mul_le_mul_of_nonneg_right ?_ hg
  have h : (∑ i ∈ s, w i*F i) ≤
      ∑ i ∈ s, (w i*f+a*(w i*G i-w i*g)) := by
    apply sum_le_sum
    intro i hi
    nlinarith only [mul_le_mul_of_nonneg_left (tangent i hi) (pos i hi)]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib,
    ← sum_mul, avg, prob, one_mul, one_mul, sub_self, mul_zero, add_zero] at h
  exact h

#print axioms forward
#print axioms no_crossing
#print axioms height_step
#print axioms frozen
#print axioms gram
#print axioms moment_ratio
#print axioms covariance
#print axioms mixtures
end FiveQuestions.Disks
