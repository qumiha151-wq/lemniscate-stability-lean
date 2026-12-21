import LengthGrowth.TwoEnds.LengthSystem

/-! # The first four powers of the physical spatial derivative in a nonaffine coordinate -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


namespace Differential

variable {r b c f g z : ℝ}

def second (z b v₁ v₂ : ℝ) :=
  z^2*v₂ - b*z^3*v₁

def third (z b c v₁ v₂ v₃ : ℝ) :=
  z^3*v₃ - 3*b*z^4*v₂ + (3*b^2*z^5 - c*z^4)*v₁

def fourth (z b c f v₁ v₂ v₃ v₄ : ℝ) :=
  z^4*v₄ - 6*b*z^5*v₃ + (15*b^2*z^6 - 4*c*z^5)*v₂ +
    (10*b*c*z^6 - 15*b^3*z^7 - f*z^5)*v₁

variable {Z B₁ B₂ V₁ V₂ V₃ : ℝ → ℝ} {v₂ v₃ v₄ : ℝ}

theorem first_rule (p : HasDerivAt Z (-b*Z s^2) s) (u : HasDerivAt V₁ v₂ s)
    (k : Z s ≠ 0) :
    HasDerivAt (fun x => Z x * V₁ x) (second (Z s) b (V₁ s) v₂ / Z s) s := by
  apply (p.mul u).congr_deriv
  rw [second]
  field_simp
  ring

theorem second_rule (p : HasDerivAt Z (-B₁ s*Z s^2) s)
    (q : HasDerivAt B₁ c s) (u : HasDerivAt V₁ (V₂ s) s) (v : HasDerivAt V₂ v₃ s)
    (k : Z s ≠ 0) :
    HasDerivAt (fun x => second (Z x) (B₁ x) (V₁ x) (V₂ x))
      (third (Z s) (B₁ s) c (V₁ s) (V₂ s) v₃ / Z s) s := by
  apply (((p.pow 2).mul v).sub ((q.mul (p.pow 3)).mul u)).congr_deriv
  simp only [third,Pi.pow_apply,Pi.mul_apply]
  field_simp
  ring

theorem third_rule (p : HasDerivAt Z (-B₁ s*Z s^2) s)
    (q : HasDerivAt B₁ (B₂ s) s) (r : HasDerivAt B₂ f s)
    (u : HasDerivAt V₁ (V₂ s) s) (v : HasDerivAt V₂ (V₃ s) s)
    (w : HasDerivAt V₃ v₄ s) (k : Z s ≠ 0) :
    HasDerivAt (fun x => third (Z x) (B₁ x) (B₂ x) (V₁ x) (V₂ x) (V₃ x))
      (fourth (Z s) (B₁ s) (B₂ s) f (V₁ s) (V₂ s) (V₃ s) v₄ / Z s) s := by
  apply ((((p.pow 3).mul w).sub (((q.const_mul 3).mul (p.pow 4)).mul v)).add
    (((((q.pow 2).const_mul 3).mul (p.pow 5)).sub (r.mul (p.pow 4))).mul u)).congr_deriv
  simp only [fourth,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  field_simp
  ring

end Differential
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Differential.first_rule
#print axioms LengthGrowth.TwoEnds.Motion.Differential.second_rule
#print axioms LengthGrowth.TwoEnds.Motion.Differential.third_rule
