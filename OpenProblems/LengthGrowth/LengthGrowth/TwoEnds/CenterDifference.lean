import LengthGrowth.TwoEnds.CenterSlice

/-! # A common power of the initial length for the six components of the source -/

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


open Chart
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

variable (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C)

include h k c

omit h k c in
theorem Control.slice (p : Control U F) (S : Strip a η C) (hx : S.In x) (t : ℝ) :
    Continuous (F S x t) :=
  (p.cont S x hx).comp ((continuous_const (y := t)).prodMk continuous_id')

omit h k c in
theorem Control.cap (p : Control U F) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : Strip a η C) x y, S.In x → S.In y → ∀ t, 0 ≤ t →
      PointCap (S.len t) (A * U S t * S.ratio x y) (F S x t - F S y t) := by
  obtain ⟨A,b,e⟩ := p.bound
  refine ⟨A,b,fun S x y hx hy t ht => ?_⟩
  have g := e S x y hx hy t ht
  have u := (g 0 ⟨le_refl _,zero_le_one.trans (S.length t)⟩).nonneg
  exact ⟨mul_nonneg u (S.nonneg x y),(p.slice S hx t).sub (p.slice S hy t),
    fun s hs => (g s hs).diff⟩

theorem core_difference :
    ∃ B : ℝ, 0 < B ∧ ∀ (S : Strip a η C) x y, S.In x → S.In y → ∀ t, 0 ≤ t →
      exp (η*t) * endNorm (S.len t) (S.P.extra x t - S.P.extra y t) ≤
        (B * S.R^2 * radius S.R * ‖x-y‖) * fade η t := by
  obtain ⟨A,p,u⟩ := slope_cap h
  obtain ⟨D,b,v⟩ := (pure h k c).cap
  have w : 0 < a.w := by linarith [h.freq.1]
  have e := factor_pos w (show 0 < η/2 by positivity)
  refine ⟨D*A*factor a.w (η/2),by positivity,fun S x y hx hy t ht => ?_⟩
  refine (mul_le_mul_of_nonneg_left (S.core_cap t (u _ (S.length t))
    (v S x y hx hy t ht)) (exp_pos _).le).trans ?_
  have g := mul_le_mul_of_nonneg_left (S.core_envelope ht)
    (mul_nonneg (mul_pos b p).le (S.nonneg x y))
  have i := ceiling_ratio S x y
  linear_combination g + D*A*factor a.w (η/2)*fade η t*i

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Control.cap
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.core_difference
