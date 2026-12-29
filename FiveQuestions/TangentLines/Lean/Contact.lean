import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Signed contacts on one line, and conversion of a contact bound into a length
bound. The area formula and the geometric evolution equations are inputs.
-/

noncomputable section
open Set
namespace FiveQuestions.Contact

/-- Contact counts above a fixed height and their complements. -/
theorem level {b d blo dlo n₀ n : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbl : 0 ≤ blo) (hdl : 0 ≤ dlo)
    (hn₀ : 0 ≤ n₀) (hn : 0 ≤ n)
    (balance : n₀ + b + blo = n + d + dlo) :
    max (b - d - n) 0 ≤ min b dlo := by
  apply le_min
  · exact max_le (by linarith) hb
  · exact max_le (by linarith) hdl

/-- Budget for a single contact after reserving a fraction of the speed square. -/
theorem budget (z u v a : ℝ) (hu : u ≠ 0) :
    u * v * (z - a * v / u) = z * u * v - a * v ^ 2 := by
  rw [mul_sub, show u * v * (a * v / u) = a * v ^ 2 by
    rw [← mul_div_assoc, div_eq_iff hu]; ring]
  ring

/-- Cancellation in a quadratic tangent-line correction after periodic integration
by parts. Each derivative is a local derivative in arclength. -/
theorem moment (p q u : ℝ) :
    u * (q^2 / 6 + p^2 / 3) - 2*p/3 -
    ((-u*q)*q + p*(1 + u*p))/3 = u*q^2/2 - p := by ring

theorem correction (u q g hθ v vx : ℝ) :
    u * (hθ - q*g) * vx + u * (-hθ * vx + g * (-v + q * vx)) =
    -(u*g*v) := by ring

theorem energy (u w : ℝ) :
    u*w - 1 + (u^2 - w^2)/2 = 2*(1 + u^2/2) - 3 - (w-u)^2/2 := by ring

theorem remainder (u p q : ℝ) :
    u^2 + (p^2 + q^2)/2 - (-u*p + u^2/2) = ((u+p)^2 + q^2)/2 := by ring

/-- Scalar comparison on a finite interval. No derivative of the cumulative
contact count is used. -/
theorem control {Z Z' q : ℝ → ℝ} {T γ A : ℝ}
    (hZ : ContinuousOn Z (Icc 0 T))
    (hZ' : ∀ x ∈ Ico 0 T, HasDerivWithinAt Z (Z' x) (Ici x) x)
    (hg : 0 < γ) (hlt : 2 * γ < 3) (ha : 0 ≤ A) (hi : Z 0 ≤ A)
    (evo : ∀ x ∈ Ico 0 T, Z' x ≤ 2 * Z x - 3 * q x)
    (contact : ∀ x ∈ Ico 0 T, Z x ≤ A + γ * q x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (3 - 2 * γ) * Z t ≤ 3 * A := by
  let r := 3 - 2 * γ
  let c := r / γ
  have hr : 0 < r := sub_pos.mpr hlt
  have hc : 0 < c := div_pos hr hg
  have hcg : c * γ = r := div_mul_cancel₀ _ hg.ne'
  let F := fun x => (r * Z x - 3 * A) * Real.exp (c * x)
  let G := fun x => (r * Z' x) * Real.exp (c*x) +
    (r * Z x - 3 * A) * (Real.exp (c*x) * c)
  have hf : ContinuousOn F (Icc 0 T) :=
    ((continuousOn_const.mul hZ).sub continuousOn_const).mul
      (continuousOn_const.mul continuousOn_id).rexp
  have hf' : ∀ x ∈ Ico 0 T, HasDerivWithinAt F (G x) (Ici x) x := by
    intro x hx
    have H := ((hZ' x hx).const_mul r).sub_const (3*A)
    have He := (((hasDerivAt_id' x).const_mul c).exp).hasDerivWithinAt (s := Ici x)
    have Ht := H.mul He
    simp only [mul_one] at Ht
    exact Ht
  have hb : ∀ x ∈ Ico 0 T, G x ≤ 0 := by
    intro x hx
    have h : r * Z' x + (r * Z x - 3 * A) * c ≤ 0 := by
      have h₁ := mul_le_mul_of_nonneg_left (evo x hx) hr.le
      have h₂ := mul_le_mul_of_nonneg_left (contact x hx) hc.le
      have h₃ := congrArg (fun y : ℝ => y * q x) hcg
      change c * γ * q x = r * q x at h₃
      have h₄ : c * γ * Z x = r * Z x := congrArg (fun y : ℝ => y * Z x) hcg
      unfold r at *
      linarith only [h₁, h₂, h₃, h₄]
    have e := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos (c*x)).le
    unfold G
    linarith only [e]
  have h₀ : F 0 ≤ 0 := by
    simp only [F, mul_zero, Real.exp_zero, mul_one]
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hi hr.le).trans
      (mul_le_mul_of_nonneg_right (by unfold r; linarith) ha))
  have hf0 := image_le_of_deriv_right_le_deriv_boundary
    (B := fun _ => (0:ℝ)) (B' := fun _ => (0:ℝ)) hf hf' h₀
    continuousOn_const (fun x _ => (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt) hb ht
  change (r * Z t - 3 * A) * Real.exp (c * t) ≤ 0 at hf0
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hf0 (Real.exp_pos _))

#print axioms level
#print axioms budget
#print axioms moment
#print axioms correction
#print axioms energy
#print axioms remainder
#print axioms control
end FiveQuestions.Contact
