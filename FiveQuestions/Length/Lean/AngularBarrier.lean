import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar estimates for zeros separating lobes with large turning. The
change of arclength variable, integral estimates and evolution are in
the accompanying paper.
-/

noncomputable section
namespace FiveQuestions.Angular

def density (a f : ℝ) : ℝ := f^2 - a*f - a^2 + 1

def potential (a : ℝ) : ℝ :=
  72/100 - 26/100*a - 109/100*a^2 - a^3 - 3/2*a^4

theorem sign_identity (a f : ℝ) :
    density a f - (f-a^3) =
      (f-(a+1)/2)^2 + (a-1)^2*(a+3/4) := by
  unfold density
  ring

theorem good_sign {a : ℝ} (ha : 0 ≤ a) (f : ℝ) :
    ((a-1)^2 + (f-a)^2)/8 ≤ density a f - (f-a^3) := by
  rw [sign_identity]
  nlinarith only [mul_nonneg ha (sq_nonneg (a-1)), sq_nonneg (a-1),
    sq_nonneg (f-(a+1)/2), sq_nonneg (f-1)]

theorem other_sign {a : ℝ} (ha : 0 ≤ a) (f : ℝ) :
    (f^2+a^2+1)/64 + potential a + 3/2*a^4 - 3/2*a*f ≤ density a f + (f-a^3) := by
  unfold density potential
  nlinarith only [sq_nonneg (63*f+16*a+32), sq_nonneg a, ha]

theorem polynomial {z : ℝ} (hz : 1/2 ≤ z) :
    (11/5)^2 * (potential z)^2 <
      48*z^4*(72/100*(2/3)^2+109/100*z^2*(314/800)^2+
        z^3*(471/1000)^2+3/2*z^4*(314/600)^2) := by
  unfold potential
  let P : ℝ := 48*z^4*(72/100*(2/3)^2+109/100*z^2*(314/800)^2+
      z^3*(471/1000)^2+3/2*z^4*(314/600)^2) - (11/5)^2 *
      (72/100 - 26/100*z - 109/100*z^2 - z^3 - 3/2*z^4)^2
  suffices 0 < P from sub_pos.mp this
  rcases lt_or_ge z (5/4) with h | h
  · have h₁ : 0 ≤ z-1/2 := sub_nonneg.mpr hz
    have h₂ : 0 < 5/4-z := sub_pos.mpr h
    have id : P =
      1227737008/102515625 * (z-1/2)^0 * (5/4-z)^8 +
      20814066608/102515625 * (z-1/2)^1 * (5/4-z)^7 +
      117960377812/102515625 * (z-1/2)^2 * (5/4-z)^6 +
      330335242112/102515625 * (z-1/2)^3 * (5/4-z)^5 +
      510612553189/102515625 * (z-1/2)^4 * (5/4-z)^4 +
      435974013887/102515625 * (z-1/2)^5 * (5/4-z)^3 +
      749635699963/410062500 * (z-1/2)^6 * (5/4-z)^2 +
      13541467439/41006250 * (z-1/2)^7 * (5/4-z)^1 +
      4672529161/102515625 * (z-1/2)^8 * (5/4-z)^0 := by
        dsimp [P]
        ring
    rw [id]
    norm_num only [pow_zero, mul_one]
    positivity
  · have h₁ : 0 ≤ z-5/4 := sub_nonneg.mpr h
    have id : P =
      4672529161/1024000000 * (z-5/4)^0 +
      2351043127/512000000 * (z-5/4)^1 +
      7223472117/51200000 * (z-5/4)^2 +
      4429891269/8000000 * (z-5/4)^3 +
      14028395011/16000000 * (z-5/4)^4 +
      291912039/400000 * (z-5/4)^5 +
      339794143/1000000 * (z-5/4)^6 +
      5276273/62500 * (z-5/4)^7 +
      22073/2500 * (z-5/4)^8 := by
        dsimp [P]
        ring
    rw [id]
    norm_num only [pow_zero, mul_one]
    positivity

theorem height {x z M : ℝ}
    (h : (x-z)^2 ≤ M) :
    x^2 ≤ 2*M + 2*z^2 := by
  nlinarith only [h,sq_nonneg (x-2*z)]

theorem absorb {a r K : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hk : 0 < K) :
    a ≤ K*r + a^5 / (K*r)^4 := by
  rcases le_or_gt a (K*r) with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤ K*r))
    rw [le_div_iff₀ (by positivity : 0 < (K*r)^4), pow_succ a 4, mul_comm a]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.le _) ha

open Finset

/-- A block may be held by a distributed weight or one endpoint.
The oscillation estimate absorbs the differences along the block. -/
theorem block {ι : Type} (S : Finset ι) (X V : ι → ℝ) {m D : ℝ}
    (hm : 0 ≤ m) (hv : ∀ j ∈ S, 0 ≤ V j)
    (weight : 1 ≤ m * ∑ j ∈ S, V j)
    (osc : ∀ j ∈ S, ∀ k ∈ S, (X j - X k)^2 ≤ m*D)
    (i : ι) (hi : i ∈ S) :
    X i ^ 2 ≤ 2*m*D + 2*m*∑ j ∈ S, V j * X j ^ 2 := by
  let p := X i ^ 2 - 2*m*D
  have hw : 0 ≤ ∑ j ∈ S, V j * X j ^ 2 :=
    sum_nonneg fun j hj => mul_nonneg (hv j hj) (sq_nonneg _)
  rcases le_or_gt p 0 with h | h
  · have he := mul_nonneg (by positivity : 0 ≤ 2*m) hw
    dsimp [p] at h
    linarith
  have hb : (∑ j ∈ S, V j) * p ≤ 2 * ∑ j ∈ S, V j * X j ^ 2 := by
    rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro j hj
    have eq : p ≤ 2*X j ^ 2 := by
      dsimp [p]
      linarith only [height (osc i hi j hj)]
    rw [show 2 * (V j * X j ^ 2) = V j * (2 * X j ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left eq (hv j hj)
  have H := mul_le_mul_of_nonneg_left hb hm
  have K := mul_le_mul_of_nonneg_right weight h.le
  dsimp [p] at H K
  linarith only [H,K]

#print axioms block
#print axioms sign_identity
#print axioms good_sign
#print axioms other_sign
#print axioms polynomial
#print axioms height
#print axioms absorb

end FiveQuestions.Angular
