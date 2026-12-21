import LengthGrowth.TwoEnds.ControlOperations

/-! # Evaluation at moving points and integration on the full path from the center -/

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

theorem longer (p : Control U F) : Control (across U) F := by
  obtain ⟨A,h,f⟩ := p.bound
  refine ⟨p.cont,A,h,fun S x y hx hy t ht s hs => ?_⟩
  have b := f S x y hx hy t ht s hs
  apply b.grow (S.nonneg _ _)
  rw [across,mul_left_comm]
  exact le_mul_of_one_le_left b.nonneg (S.length t)

theorem center (p : Control U F) :
    Control U (fun S x t _ => F S x t 0) := by
  obtain ⟨A,h,f⟩ := p.bound
  exact ⟨fun S x hx => (p.cont S x hx).comp (continuous_fst.prodMk (continuous_const (y := (0:ℝ)))),
    A,h,fun S x y hx hy t ht _ _ => f S x y hx hy t ht 0 ⟨le_rfl,zero_le_one.trans (S.length t)⟩⟩

theorem endValue (p : Control U F) :
    Control U (fun S x t _ => F S x t (S.len t)) := by
  obtain ⟨A,h,f⟩ := p.bound
  exact ⟨fun S x hx => (p.cont S x hx).comp
    (continuous_fst.prodMk (S.len_cont.comp continuous_fst)),A,h,
    fun S x y hx hy t ht _ _ => f S x y hx hy t ht _ ⟨zero_le_one.trans (S.length t),le_rfl⟩⟩

theorem integrate (p : Control U F) :
    Control (across U) (fun S x t s => ∫ r in (0:ℝ)..s, F S x t r) := by
  obtain ⟨A,h,f⟩ := p.bound
  refine ⟨fun S x hx => moving_integral (p.cont S x hx),
    A,h,fun S x y hx hy t ht s hs => ?_⟩
  have c (x : Sources) (e : S.In x) : Continuous (F S x t) :=
    (p.cont S x e).comp ((continuous_const (y := t)).prodMk continuous_id')
  have q := f S x y hx hy t ht
  have b := Pair.integral (c x hx) (c y hy) hs.1
    (fun r hr => q r ⟨hr.1,hr.2.trans hs.2⟩)
  apply b.grow (S.nonneg _ _)
  rw [across,mul_left_comm A]
  exact mul_le_mul_of_nonneg_right hs.2 (q s hs).nonneg

end Control
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Control.endValue
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Control.integrate
