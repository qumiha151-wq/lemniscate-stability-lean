import LengthGrowth.TwoEnds.UniformControl

/-! # Scale comparison, scalar multiplication and reciprocal estimates -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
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


open Chart
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

namespace Control

theorem grow (p : Control U F) (e : ∀ S t, 0 ≤ t → U S t ≤ V S t) : Control V F := by
  obtain ⟨A,h,f⟩ := p.bound
  exact ⟨p.cont,A,h,fun S x y hx hy t ht s hs =>
    (f S x y hx hy t ht s hs).grow (S.nonneg _ _) (mul_le_mul_of_nonneg_left (e S t ht) h.le)⟩

theorem compare (p : Control U F) (hB : 0 < B)
    (e : ∀ S t, 0 ≤ t → U S t ≤ B * V S t) : Control V F := by
  obtain ⟨A,h,f⟩ := p.bound
  refine ⟨p.cont,A*B,by positivity,fun S x y hx hy t ht s hs => ?_⟩
  rw [mul_assoc]
  exact (f S x y hx hy t ht s hs).grow (S.nonneg _ _) (mul_le_mul_of_nonneg_left (e S t ht) h.le)

theorem left (p : Control one F) (q : Control U G) :
    Control U (fun S x t s => F S x t s * G S x t s) :=
  (p.mul q).grow fun _ _ _ => (one_mul _).le

theorem right (p : Control U F) (q : Control one G) :
    Control U (fun S x t s => F S x t s * G S x t s) :=
  (p.mul q).grow fun _ _ _ => (mul_one _).le

theorem constant (a : Profile) (η C r : ℝ) :
    Control one (fun (_ : Strip a η C) _ _ _ => r) :=
  ⟨fun _ _ _ => continuous_const,|r|+1,by positivity,fun S x y _ _ _ _ _ _ =>
    Pair.const (S.nonneg x y) (by rw [one,mul_one]; linarith)⟩

theorem times (p : Control U F) (r : ℝ) : Control U (fun S x t s => r * F S x t s) :=
  (constant a η C r).left p

theorem inv (p : Control one F) (j : ∀ S x, S.In x → ∀ t s, 1/2 ≤ F S x t s) :
    Control one (fun S x t s => (F S x t s)⁻¹) := by
  obtain ⟨A,h,f⟩ := p.bound
  refine ⟨fun S x hx => (p.cont S x hx).inv₀
    (fun z => ((by norm_num : (0:ℝ) < 1/2).trans_le (j S x hx z.1 z.2)).ne'),
    2+4*A,by positivity,fun S x y hx hy t ht s hs => ?_⟩
  have m := (f S x y hx hy t ht s hs).reciprocal (j S x hx t s) (j S y hy t s) (S.nonneg _ _)
  simpa only [one,mul_one] using m

theorem pow (p : Control one F) (k : ℕ) :
    Control one (fun S x t s => F S x t s ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact constant a η C 1
  | succ n ih => simp only [pow_succ]; exact ih.left p

end Control
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Control.compare
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Control.inv
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Control.pow
