import SolitonClassification.Ray.BoxMiranda
import Mathlib.Tactic.DeriveFintype

/-!
Gluing an arbitrary chain. There are n+1 short arcs and n interior midpoints.
The analytic inputs are uniform scalar errors and the three boundary tests
of §2. The number n does not enter the error budget.
-/

noncomputable section
open Set
namespace FiveQuestions.Words
set_option maxHeartbeats 600000

inductive Axis (n : ℕ) where
  | z
  | k (i : Fin (n+1))
  | y (i : Fin (n+1))
  | r (i : Fin (n+1))
  | h (i : Fin n)
  | phase (i : Fin n)
  | energy (i : Fin (n+2))
  deriving Fintype

variable {n : ℕ}
abbrev Point (n : ℕ) := Axis n → ℝ

structure Matches (n : ℕ) where
  left : Fin (n+1) → ℝ
  right : Fin (n+1) → ℝ
  near : Fin (n+1) → ℝ
  far : Fin (n+1) → ℝ
  time : Fin (n+2) → ℝ
  split : Fin n → ℝ
  drift : ℝ
  flip : Fin (n+1) → ℝ

def Matches.closed (m : Matches n) : Prop :=
  (∀ i, m.left i = 0 ∧ m.right i = 0 ∧ m.near i = 0 ∧ m.far i = 0) ∧
  (∀ j, m.time j = 0) ∧ ∀ j, m.split j = 0

def Matches.balance (m : Matches n) (i : Fin (n+1)) : ℝ :=
  m.near i - m.far i - m.drift * (m.left i + m.right i)
    + m.time i.succ - m.time i.castSucc

def Matches.rows (m : Matches n) : Point n
  | .z => m.left 0
  | .k i => (Fin.lastCases 0 (fun j => m.left j.succ) i : ℝ) - m.right i
  | .y i => m.flip i * m.balance i
  | .r i => -m.near i
  | .h i => m.left i.succ
  | .phase i => m.split i
  | .energy i => m.time i

theorem Matches.close_of_rows (m : Matches n) (he : ∀ i, m.flip i ≠ 0)
    (h : m.rows = 0) : m.closed := by
  have zero (a : Axis n) : m.rows a = 0 := congrFun h a
  have hl : ∀ i, m.left i = 0 := by
    intro i
    refine Fin.cases (zero .z) (fun j => zero (.h j)) i
  have ht : ∀ j, m.time j = 0 := fun j => zero (.energy j)
  refine ⟨?_, ht, fun j => zero (.phase j)⟩
  intro i
  have hr : m.right i = 0 := by
    have a := zero (.k i)
    simp only [rows] at a
    have z : (Fin.lastCases 0 (fun j : Fin n => m.left j.succ) i : ℝ) = 0 := by
      induction i using Fin.lastCases <;> simp [hl]
    rw [z, zero_sub, neg_eq_zero] at a
    exact a
  have hn : m.near i = 0 := neg_eq_zero.mp (zero (.r i))
  have b : m.balance i = 0 := (mul_eq_zero.mp (zero (.y i))).resolve_left (he i)
  refine ⟨hl i, hr, hn, ?_⟩
  simpa [balance, ht, hn, hr, hl] using b

/-- First-order matching data at one short arc. -/
theorem balance_model (u v z h₀ h₁ p q d₀ d₁ t₀ t₁ c r g : ℝ) :
    (d₀+g+c*h₀-r-p) - (d₁+g-c*h₁-r-q) -
      c*((h₀+z-u)+(h₁-z-v)) + (d₁-t₁)-(d₀-t₀)
    = q-p+c*(u+v)-(t₁-t₀) := by ring

theorem balanced : 3*(17/20:ℝ) + 2*(-51/40) = 0 := by norm_num

/-- The four local error terms and the two phase errors stay local. -/
theorem balance_error {a b c d s t r : ℝ}
    (ha : |a| ≤ 1/100000) (hb : |b| ≤ 1/100000) (hc : |c| ≤ 1/100000)
    (hd : |d| ≤ 1/100000) (hs : |s| ≤ 1/100000) (ht : |t| ≤ 1/100000)
    (hr : |r| ≤ 1) : |a-b-r*(c+d)+s-t| ≤ 6/100000 := by
  have h : |r*(c+d)| ≤ 2/100000 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hr (abs_nonneg (c+d))
    linarith only [h1, abs_add_le c d, hc, hd]
  rw [abs_le] at ha hb hs ht h ⊢
  constructor <;> linarith

def cap (i : Fin (n+1)) : ℝ := if i.val = 0 then 435/10000 else 55/1000

/-- Uniform limits and boundary margins. The auxiliary rows have their
ordinary scalar box estimates, but no sign hypothesis on a coupled row
is required. The letter after the first is always of the second type. -/
structure Witness (a b p : Point n) (m : Matches n) where
  u : Fin (n+1) → ℝ
  v : Fin (n+1) → ℝ
  law : Fin (n+1) → ℝ
  zlo : -16/1000 ≤ p .z
  zhi : p .z ≤ 12/1000
  zfirst : p .z = a .z → p .z = -16/1000
  zlast : p .z = b .z → p .z = 12/1000
  headLo : -158/10000 ≤ u 0
  headHi : u 0 ≤ 11/1000
  uLo : ∀ i, -26/1000 ≤ u i
  uHi : ∀ i, u i ≤ 22/1000
  nextHi : ∀ i : Fin n, i.val = 0 → u i.succ ≤ 11/1000
  vLo : ∀ i, p (.k i) = a (.k i) → v i ≤ -55/1000
  vHi : ∀ i, p (.k i) = b (.k i) → cap i ≤ v i
  head : |m.left 0 - (p .z - u 0)| ≤ 1/100000
  jump : ∀ i : Fin n,
    |m.left i.succ - m.right i.castSucc -
      (v i.castSucc - u i.succ + 2 * p .z)| ≤ 2/100000
  tail : |-m.right (Fin.last n) - (v (Fin.last n) + p .z)| ≤ 1/100000
  sign : ∀ i, m.flip i ≠ 0
  yLo : ∀ i, p (.y i) = a (.y i) → law i ≤ -35/100000
  yHi : ∀ i, p (.y i) = b (.y i) → 35/100000 ≤ law i
  err : ∀ i, |m.flip i * m.balance i - law i| ≤ 6/100000
  lowH : ∀ i, p (.h i) = a (.h i) → m.left i.succ ≤ 0
  highH : ∀ i, p (.h i) = b (.h i) → 0 ≤ m.left i.succ
  lowR : ∀ i, p (.r i) = a (.r i) → 0 ≤ m.near i
  highR : ∀ i, p (.r i) = b (.r i) → m.near i ≤ 0
  lowTime : ∀ i, p (.energy i) = a (.energy i) → m.time i ≤ 0
  highTime : ∀ i, p (.energy i) = b (.energy i) → 0 ≤ m.time i
  lowSplit : ∀ i, p (.phase i) = a (.phase i) → m.split i ≤ 0
  highSplit : ∀ i, p (.phase i) = b (.phase i) → 0 ≤ m.split i

namespace Witness
variable {a b p : Point n} {m : Matches n}

theorem lower (w : Witness a b p m) (j : Axis n) (hj : p j = a j) :
    m.rows j ≤ 0 := by
  cases j with
  | z =>
    change m.left 0 ≤ 0
    linarith only [(abs_le.mp w.head).2, w.zfirst hj, w.headLo]
  | k i =>
    have h := w.vLo i hj
    clear hj
    revert h
    induction i using Fin.lastCases with
    | last =>
      intro h
      simp only [Matches.rows, Fin.lastCases_last]
      linarith only [h, (abs_le.mp w.tail).2, w.zhi]
    | cast i =>
      intro h
      simp only [Matches.rows, Fin.lastCases_castSucc]
      linarith only [h, (abs_le.mp (w.jump i)).2, w.zhi, w.uLo i.succ]
  | y i =>
    change m.flip i * m.balance i ≤ 0
    linarith only [w.yLo i hj, (abs_le.mp (w.err i)).2]
  | r i => exact neg_nonpos.mpr (w.lowR i hj)
  | h i => exact w.lowH i hj
  | phase i => exact w.lowSplit i hj
  | energy i => exact w.lowTime i hj

theorem upper (w : Witness a b p m) (j : Axis n) (hj : p j = b j) :
    0 ≤ m.rows j := by
  cases j with
  | z =>
    change 0 ≤ m.left 0
    linarith only [(abs_le.mp w.head).1, w.zlast hj, w.headHi]
  | k i =>
    have h := w.vHi i hj
    clear hj
    revert h
    induction i using Fin.lastCases with
    | last =>
      intro h
      simp only [Matches.rows, Fin.lastCases_last]
      unfold cap at h
      split at h <;> linarith only [h, (abs_le.mp w.tail).1, w.zlo]
    | cast i =>
      intro h
      simp only [Matches.rows, Fin.lastCases_castSucc]
      simp only [cap, Fin.val_castSucc] at h
      split at h
      · rename_i h0
        linarith only [h, (abs_le.mp (w.jump i)).1, w.zlo, w.nextHi i h0]
      · linarith only [h, (abs_le.mp (w.jump i)).1, w.zlo, w.uHi i.succ]
  | y i =>
    change 0 ≤ m.flip i * m.balance i
    linarith only [w.yHi i hj, (abs_le.mp (w.err i)).1]
  | r i => exact neg_nonneg.mpr (w.highR i hj)
  | h i => exact w.highH i hj
  | phase i => exact w.highSplit i hj
  | energy i => exact w.highTime i hj
end Witness

/-- Uniform matching for any finite number of short arcs. -/
theorem simultaneous {a b : Point n} (m : Point n → Matches n)
    (hab : a ≤ b)
    (cont : ContinuousOn (fun p => (m p).rows) (Icc a b))
    (data : ∀ p ∈ Icc a b, Nonempty (Witness a b p (m p))) :
    ∃ p ∈ Icc a b, (m p).closed := by
  obtain ⟨p,hp,h⟩ := ClosedSimilarity.Limits.Ray.miranda hab cont
    (fun q hq => (data q hq).some.lower) (fun q hq => (data q hq).some.upper)
  exact ⟨p,hp,(m p).close_of_rows (data p hp).some.sign h⟩

end FiveQuestions.Words
#print axioms FiveQuestions.Words.balance_model
#print axioms FiveQuestions.Words.balance_error
#print axioms FiveQuestions.Words.balanced
#print axioms FiveQuestions.Words.simultaneous
