import LengthGrowth.TwoEnds.LengthContinuity

/-! # Nonlinear length and closure equations with prescribed or contractive curvature forcing -/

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


open Gauge
namespace System
variable (D : System a n R l m η C B)

structure Coupled (F : Sources → Loads) (x : Sources) : Prop where
  fixed : D.U.Fixed F D.rates x
  closed : Matched n m l (Closing.actual a m l (D.U.data x))
  positive : ∀ t, 0 < (D.span x t).1 ∧ 0 < (D.span x t).2
  start : D.span x 0 = (l,m)
  regular : ContDiffOn ℝ 1 (D.span x) (Ici 0)
  equation : ∀ t, 0 ≤ t → HasDerivWithinAt (D.span x) (D.endFlux x t) (Ici 0) t
  limit : Tendsto (fun t => D.span x t - (lengthAt l a.w t,lengthAt m a.w t)) atTop
    (𝓝 (limitOf η (D.U.S x).2))

theorem couple {F : Sources → Loads} (v : D.U.Fixed F D.rates x) :
    D.Coupled F x :=
  ⟨v,v.2.2.2,D.span_pos v.1,D.span_zero x,D.span_c1 v.1 v.2.2.1,
    fun _ ht => D.span_law v.1 v.2.2.1 ht,D.span_limit x⟩

theorem solve (v : SmallMap R D.rates) {F : Sources → Loads} (f : SmallMap R F) :
    ∃! x, D.Coupled F x := by
  obtain ⟨x,e,k⟩ := D.U.solve D.front D.lengths.1 D.lengths.2 D.ready.small f v
  exact ⟨x,D.couple e,fun y p => k y p.fixed⟩

theorem size {F : Sources → Loads} (v : SmallMap R D.rates) (f : SmallMap R F)
    (b : F 0 = D.Z.input.1.1) (e : D.Coupled F x) :
    ‖x‖ ≤ 2 * (B * radius R^2) := by
  have r := fixed_size D.U D.front D.lengths.1 D.lengths.2 D.ready f v e.fixed
  rw [D.rates_zero,b] at r
  exact r.trans (mul_le_mul_of_nonneg_left D.Z.size (by norm_num))

end System

theorem nonlinear_lengths (h : Matching.Front a) :
    ∃ η C B : ℝ, 0 < η ∧ η < a.w/1024 ∧ 1 ≤ C ∧ 0 < B ∧
      ∀ᶠ R : ℝ in atTop, ∀ n : ℤ, |(n:ℝ)*π| ≤ R →
        ∃ D : System a n R (plusEnd n R) (minusEnd n R) η C B,
          SmallMap R D.rates ∧
          (∀ F : Sources → Loads, SmallMap R F → ∃! x, D.Coupled F x) ∧
          (∀ g : Loads, ‖g‖ ≤ radius R/2 → ∃! x, D.Coupled (fun _ => g) x) := by
  obtain ⟨η,C,B,k,j,c,b,v⟩ := systems h
  refine ⟨η,C,B,k,j,c,b,?_⟩
  filter_upwards [v,System.rates_small h k c] with R e p
  intro n i
  obtain ⟨D⟩ := e n i
  exact ⟨D,p D,fun _ f => D.solve (p D) f,fun _ g => D.solve (p D) (SmallMap.constant g)⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.solve
#print axioms LengthGrowth.TwoEnds.Motion.System.size
#print axioms LengthGrowth.TwoEnds.Motion.nonlinear_lengths
