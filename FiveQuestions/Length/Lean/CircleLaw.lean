module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Scalar calculations and endpoint currents in the circular limit. -/
public noncomputable section
open MeasureTheory Set
namespace FiveQuestions.CircleLaw

/-- Perturbation in u²-1. Here p, r, s, w denote spatial derivatives
of u in increasing order. The time derivative is material. -/
theorem remainder {u : ℝ → ℝ} {t p r s w : ℝ}
    (h : HasDerivAt u
      (-2*w-5*u t^2*r-6*u t*p^2-u t^5+u t) t) :
    let z := u t^2-1
    let z₂ := 2*u t*r+2*p^2
    let z₄ := 2*u t*w+8*p*s+6*r^2
    HasDerivAt (fun x => u x^2-1)
      (-2*z₄-5*z₂-4*z+16*p*s+12*r^2+(10-12*u t^2)*p^2-
       10*u t*z*r-2*z^2*(u t^2+2)) t := by
  intro z z₂ z₄
  convert (h.pow 2).sub_const 1 using 1
  <;> first | rfl | (dsimp [z,z₂,z₄]; ring)

theorem spectrum (x : ℝ) :
    7/8 ≤ 2*x^4-5*x^2+4 := by
  nlinarith only [sq_nonneg (x^2-5/4)]

theorem transport {a b c : ℝ} (hb : 0 ≤ b)
    (h : b ≤ a+c) : b^2 ≤ 2*a^2+2*c^2 := by
  nlinarith only [mul_self_le_mul_self hb h,sq_nonneg (a-c)]

theorem center {Y u N : ℝ → ℝ} {t f d p T : ℝ}
    (hy : HasDerivAt Y (-Y t-f*N t) t) (hu : HasDerivAt u d t)
    (hn : HasDerivAt N (p*T) t) :
    HasDerivAt (fun s => Y s + u s*N s)
      (-(Y t+u t*N t)+(u t-f+d)*N t+u t*p*T) t := by
  convert hy.add (hu.mul hn) using 1 <;> first | rfl | ring

/-- A single arc of fixed sign, possibly having multiple zeroes
at either end. F is the normalized force derivative. -/
theorem arc {F D : ℝ → ℝ} (a b σ : ℝ)
    (h : ∀ x ∈ uIcc a b, HasDerivAt F (D x) x)
    (hi : IntervalIntegrable D volume a b) :
    (∫ x in a..b, -σ * D x) = σ*F a-σ*F b := by
  rw [intervalIntegral.integral_const_mul,
     intervalIntegral.integral_eq_sub_of_hasDerivAt h hi]
  ring

/-- p maps each endpoint to its predecessor. σ i is the sign
immediately to its right. Ω i is the angular velocity at the endpoint. -/
theorem jump {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) (σ Ω : ι → ℝ) :
    (∑ i, σ i * (Ω (p.symm i) - Ω i)) =
    -2 * ∑ i, (σ i-σ (p i))/2 * Ω i := by
  have he : (∑ i, σ i * Ω (p.symm i)) = ∑ i, σ (p i) * Ω i := by
    simpa using (Equiv.sum_comp p (fun i => σ i * Ω (p.symm i))).symm
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [he, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem common_motion {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) (σ : ι → ℝ)
    (b : ℝ) : -2 * (∑ i, (σ i-σ (p i))/2*b) = 0 := by
  rw [← jump p σ (fun _ => b)]
  simp

theorem fronts (ω : ℝ) :
    -2*(1*(-2*ω)+(-1)*(2*ω))=8*ω := by ring

theorem length_error {a b u v C : ℝ} (ha : |a-u| ≤ C) (hb : |b-v| ≤ C) :
    |(b-a)-(v-u)| ≤ 2*C := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem directions {a b n q C : ℝ}
    (hn : a-b=2*n) (h : |a+b-q| ≤ C) :
    |a-(q/2+n)| ≤ C/2 ∧ |b-(q/2-n)| ≤ C/2 := by
  simp only [abs_le] at h ⊢
  constructor <;> constructor <;> linarith

#print axioms remainder
#print axioms spectrum
#print axioms transport
#print axioms center
#print axioms arc
#print axioms jump
#print axioms common_motion
#print axioms fronts
#print axioms length_error
#print axioms directions
end FiveQuestions.CircleLaw
