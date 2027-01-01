module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Projected oscillations on a cylinder. Separation of paths in
the plane is a geometric input. The combinatorics below counts
an arbitrary number of visits to one component as one charge. -/
public noncomputable section
open Finset Set MeasureTheory
namespace FiveQuestions.Crossings

def Returns (f : ℕ → ℕ) (k i : ℕ) : Prop :=
  ∃ t, i < t ∧ t < k ∧ f i = f t

def NoCross (f : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → d < k →
    f a = f c → f b = f d → f a = f b

/-- If i is not the last visit to its component, the next mark
must be the first visit to another component. -/
theorem first_after {f : ℕ → ℕ} {k i : ℕ}
    (ha : ∀ j, j+1 < k → f j ≠ f (j+1)) (hn : NoCross f k)
    (hi : Returns f k i) : i+1 < k ∧ ∀ j, j ≤ i → f j ≠ f (i+1) := by
  obtain ⟨t,hit,ht,hft⟩ := hi
  have ht' : i+1 < t := by
    by_contra hh
    have he : t = i+1 := by omega
    subst t
    exact ha i ht hft
  refine ⟨by omega, fun j hj he => ?_⟩
  rcases hj.eq_or_lt with h|h
  · subst j
    exact ha i (by omega) he
  · have hb := hn j i (i+1) t h (by omega) ht' ht he hft
    exact ha i (by omega) (hb.symm.trans he)

theorem noncrossing {f : ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    (ha : ∀ j, j+1 < k → f j ≠ f (j+1)) (hn : NoCross f k) :
    k+1 ≤ 2*((Finset.range k).image f).card := by
  classical
  let S := Finset.range k
  let U := S.image f
  have h0 : f 0 ∈ U := mem_image_of_mem f (mem_range.mpr hk)
  have hu := card_erase_add_one h0
  have left : (S.filter (Returns f k)).card ≤ (U.erase (f 0)).card := by
    apply card_le_card_of_injOn (fun i => f (i+1))
    · intro i hi
      obtain ⟨hb,hc⟩ := first_after ha hn (mem_filter.mp hi).2
      exact mem_erase.mpr ⟨(hc 0 (Nat.zero_le _)).symm,
        mem_image_of_mem f (mem_range.mpr hb)⟩
    · intro i hi j hj hij
      rcases lt_trichotomy i j with h|h|h
      · exact ((first_after ha hn (mem_filter.mp hj).2).2 (i+1) (by omega) hij).elim
      · exact h
      · exact ((first_after ha hn (mem_filter.mp hi).2).2 (j+1) (by omega) hij.symm).elim
  have right : (S.filter (fun i => ¬ Returns f k i)).card ≤ U.card := by
    apply card_le_card_of_injOn f
    · intro i hi
      exact mem_image_of_mem f (mem_filter.mp hi).1
    · intro i hi j hj he
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with h|h|h
      · exact (hi' ⟨j,h,mem_range.mp hj,he⟩).elim
      · exact h
      · exact (hj' ⟨i,h,mem_range.mp hi,he.symm⟩).elim
  have hc := card_filter_add_card_filter_not (s := S) (Returns f k)
  have hs : S.card = k := card_range _
  change k+1 ≤ 2*U.card
  omega

/-- Add all gaps between old marks, including empty gaps and the
case with only one old mark. The no-old case uses noncrossing directly. -/
theorem cylinder {ι : Type*} (u : Finset ι) (k m : ι → ℕ)
    (n g : ℕ) (ht : ∑ i ∈ u, (k i+1) = 2*n)
    (hg : ∑ i ∈ u, (if k i % 2 = 0 then 1 else 0) = 2*g)
    (hm : ∀ i ∈ u, 0 < k i → k i+1 ≤ 2*m i) :
    n ≤ g+∑ i ∈ u, m i := by
  have step : ∑ i ∈ u, (k i+1) ≤
      ∑ i ∈ u, ((if k i % 2 = 0 then 1 else 0)+2*m i) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := hm i hi
    split <;> omega
  rw [ht, Finset.sum_add_distrib,hg,← Finset.mul_sum] at step
  omega

theorem charge {M D H a : ℝ} (ha : 0 < a) (hh : a ≤ H)
    (hf : H^3 ≤ M*D) : 1 ≤ M*D / a^3 := by
  rw [one_le_div (by positivity : 0 < a^3)]
  exact (pow_le_pow_left₀ ha.le hh 3).trans hf

theorem tail {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, 1/x^3) = 1/(2*a^2)-1/(2*b^2) := by
  have pos : ∀ x ∈ uIcc a b, 0 < x := by
    rw [uIcc_of_le hab]
    exact fun x hx => ha.trans_le hx.1
  let F := fun x : ℝ => -1/(2*x^2)
  have h : ∀ x ∈ uIcc a b, HasDerivAt F (1/x^3) x := by
    intro x hx
    have hx0 := pos x hx
    have hd := (hasDerivAt_const x (-1:ℝ)).div
      (((hasDerivAt_id' x).pow 2).const_mul 2)
      (show 2*x^2 ≠ 0 by positivity)
    convert hd using 1 <;> first | rfl | (simp only [Pi.pow_apply]; field_simp; ring)
  have hi : IntervalIntegrable (fun x : ℝ => 1/x^3) volume a b :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div
      (continuousOn_id.pow 3) (fun x hx => (pow_pos (pos x hx) 3).ne'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi]
  dsimp only [F]
  ring

theorem integrated {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2*(a/a^3+(∫ x in a..b,1/x^3)) ≤ 3/a^2 := by
  rw [tail ha hab]
  have hb := ha.trans_le hab
  have h : a/a^3 = 1/a^2 := by field_simp
  rw [h]
  have hp : 0 ≤ 1/(2*b^2) := by positivity
  rw [show 1/(2*a^2) = (1/a^2)/2 by ring,show 3/a^2 = 3*(1/a^2) by ring]
  linarith only [hp]

theorem choose_width {δ v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d)
    (h : ∀ a : ℝ, 0 < a → δ ≤ a*v+d/a^2) :
    δ^3 ≤ 8*d*v^2 := by
  by_cases hg : 0 < δ
  · have hi := h (δ/(2*v)) (by positivity)
    field_simp at hi
    nlinarith
  · exact le_trans (show δ^3 ≤ 0 by nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hg) (sq_nonneg δ)]) (by positivity)

#print axioms first_after
#print axioms noncrossing
#print axioms cylinder
#print axioms charge
#print axioms tail
#print axioms integrated
#print axioms choose_width
end FiveQuestions.Crossings
