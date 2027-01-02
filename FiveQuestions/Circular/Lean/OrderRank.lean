module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Weighted cancellation on the cycle in AllOrders and the rank count
in the presence of a full set of exponential variables. -/
public noncomputable section
open Finset
namespace FiveQuestions.OrderRank

variable {ι : Type*} [Fintype ι]

theorem weights [Nonempty ι] (w : ι → ℂ) (l : ι → ℝ) (c : ℂ)
    (h : ∀ i, 0 < (c*w i).re) (hl : ∀ i, 0 < l i) :
    (∑ i, w i * (l i : ℂ)) ≠ 0 := by
  have hp : 0 < (c * ∑ i, w i * (l i : ℂ)).re := by
    simp only [mul_sum, ← mul_assoc, Complex.re_sum]
    apply sum_pos _ univ_nonempty
    intro i _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos (h i) (hl i)
  intro he
  simp [he] at hp

/-- The input at a vertex is the right output at its predecessor.
b includes the common scale, u the known part of the reading. -/
theorem cycle (p : Equiv.Perm ι) (w a d y u l : ι → ℂ) (b : ℂ)
    (hw : ∀ i, w i*a i = w (p i)*d i)
    (h : ∀ i, a (p i)*y (p i) - d i*y i = l (p i)*b+u (p i)) :
    (∑ i, w i*l i)*b + (∑ i, w i*u i) = 0 := by
  have hs : ∑ i, w i*(l i*b + u i) =
      ∑ i, (w (p i)*(a (p i)*y (p i))-w i*(a i*y i)) := by
    rw [← Equiv.sum_comp p (fun i => w i*(l i*b + u i))]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← h i, mul_sub, ← mul_assoc (w (p i)) (d i), ← hw i, mul_assoc]
  rw [sum_sub_distrib,Equiv.sum_comp p (fun i => w i*(a i*y i)),sub_self] at hs
  simp only [mul_add,← mul_assoc,sum_add_distrib, ← sum_mul] at hs
  exact hs

theorem pitch_unique (p : Equiv.Perm ι) (w a d y z u l : ι → ℂ) (b c : ℂ)
    (hw : ∀ i, w i*a i = w (p i)*d i)
    (hn : (∑ i, w i*l i) ≠ 0)
    (h : ∀ i, a (p i)*y (p i) - d i*y i = l (p i)*b+u (p i))
    (k : ∀ i, a (p i)*z (p i) - d i*z i = l (p i)*c+u (p i)) :
    b = c :=
  mul_left_cancel₀ hn (add_right_cancel ((cycle p w a d y u l b hw h).trans
    (cycle p w a d z u l c hw k).symm))

/-- Ratios in the kernel are the ratios of the vertex weights. -/
theorem advance {x y a d w v : ℂ} (hd : w*a = v*d)
    (h : a*x=d*y) (hn : a ≠ 0) :
    v*x = w*y := by
  apply mul_left_cancel₀ hn
  calc
    a*(v*x) = v*(a*x) := by ring
    _ = v*d*y := by rw [h, mul_assoc]
    _ = a*(w*y) := by rw [← hd]; ring

theorem rank_cases {R s e d D : ℕ} (h₁ : 2*e ≤ R)
    (h₂ : R ≤ 2*s) (h₃ : R+1 ≤ D+e)
    (h₄ : D+s ≤ R+2) (h₅ : D ≤ d)
    (h₆ : R = 2*e → d ≤ e)
    (h₇ : R = 2*e+1 → d ≤ e+1) :
    R = 2*e+2 ∧ s = e+1 ∧ D = e+3 := by omega

theorem open_chain {R s e d D : ℕ} (h₁ : 2*e ≤ R)
    (h₂ : R ≤ 2*s) (h₃ : R+1 ≤ D+e)
    (h₄ : D+s ≤ R+1) (h₅ : D ≤ d)
    (h₆ : R = 2*e → d ≤ e) : False := by omega

#print axioms weights
#print axioms cycle
#print axioms pitch_unique
#print axioms advance
#print axioms rank_cases
#print axioms open_chain
end FiveQuestions.OrderRank
