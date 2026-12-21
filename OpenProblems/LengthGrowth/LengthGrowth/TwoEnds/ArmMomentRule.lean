import LengthGrowth.TwoEnds.WeightedMoment

/-! # Combining two weak time identities and the moving moment on an arm -/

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

namespace Weak
variable {f g p q : ℝ → ℝ → ℝ}

variable {φ ψ : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℝ}

theorem Identity.sum {p q : ℝ → ℝ} (h : Identity u v) (k : Identity p q) :
    Identity (fun t => u t + p t) (fun t => v t + q t) := by
  intro φ j a b
  obtain ⟨i,e⟩ := h φ j a b
  obtain ⟨r,d⟩ := k φ j a b
  have eq (t : ℝ) : deriv φ t*(u t + p t) + φ t*(v t + q t) =
      (deriv φ t*u t + φ t*v t) + (deriv φ t*p t + φ t*q t) := by ring
  dsimp only
  simp_rw [eq]
  exact ⟨i.add r,by rw [integral_add i r,e,d,zero_add]⟩

theorem Identity.replace {p q : ℝ → ℝ} (h : Identity u v)
    (a : p =ᵐ[half] u) (b : q =ᵐ[half] v) : Identity p q := by
  intro φ j k c
  obtain ⟨i,e⟩ := h φ j k c
  have eq : (fun t => deriv φ t*p t + φ t*q t) =ᵐ[half]
      fun t => deriv φ t*u t + φ t*v t := by
    filter_upwards [a,b] with t r d
    rw [r,d]
  exact ⟨i.congr eq.symm,(integral_congr_ae eq).trans e⟩

theorem avg_cont (h : Continuous (Function.uncurry f)) : Continuous (avg f) := by
  have e : Continuous (fun t => ∫ s in (0:ℝ)..1, f t s) :=
    (moving_integral h).comp (continuous_id'.prodMk continuous_const)
  simp only [intervalIntegral.integral_of_le zero_le_one] at e
  exact e

end Weak
open Weak
namespace Gauge.Strip
variable (S : Strip a η C)

theorem moment_rule (hx : S.In x) {U V : ℝ → ℝ → ℝ} (k : Weight U V) :
    Continuous (avg (fun t s => U t s * S.P.unitValue x t s)) ∧
    Identity (avg (fun t s => U t s * S.P.unitValue x t s))
      (avg (fun t s => V t s * S.P.unitValue x t s + U t s * S.P.unitRate x t s)) :=
  ⟨avg_cont (f := fun t s => U t s * S.P.unitValue x t s)
    (k.value.mul (S.value_cont hx)),k.identity (S.weak_unit hx) (local_cont (S.value_cont hx))
      (S.unit_local hx)⟩

end Gauge.Strip
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.moment_rule
#print axioms LengthGrowth.TwoEnds.Motion.Weak.Identity.sum
