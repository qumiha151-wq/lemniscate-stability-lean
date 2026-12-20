import SolitonClassification.Sheets.QuadraticBounds

/-! # Secant estimates for an opening between two flat arcs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace LocalArc

structure Control (f : Track) (I : Set ℝ) (c C ε : ℝ) : Prop where
  dx : Differentiable ℝ f.X
  dy : Differentiable ℝ f.Y
  low : ∀ t∈I, 6*c*t^2-C*ε ≤ deriv f.X t
  high : ∀ t∈I, |deriv f.X t|≤C*(t^2+ε)
  rise : ∀ t∈I, deriv f.Y t∈Icc c C

variable {f g : Track} {I : Set ℝ} {a b u v c C ε : ℝ}

theorem Control.product (h : Control f I c C ε) (z : Control g I c C ε)
    (i : 0<c) (p : 0<C) (j : 0<ε) (k : Convex ℝ I)
    (ha : a∈I) (hb : b∈I) (hu : u∈I) (hv : v∈I) :
    c^2*a^2-C^2*ε ≤ rate f.X a u*rate g.Y b v := by
  obtain ⟨t,r,e⟩ := rate_point z.dy k hb hv
  rw [e]
  obtain ⟨l,w⟩ := z.rise t r
  have x := quadratic_rate h.dx k ha hu i h.low
  linarith [mul_le_mul_of_nonneg_right x (i.le.trans l),
    mul_le_mul_of_nonneg_left l (show 0≤c*a^2 by positivity),
    mul_le_mul_of_nonneg_left w (show 0≤C*ε by positivity)]

def threshold (c C : ℝ) := 2*C^2/c^2

theorem Control.positive (h : Control f I c C ε) (z : Control g I c C ε)
    (i : 0<c) (p : 0<C) (j : 0<ε) (k : Convex ℝ I)
    (ha : a∈I) (hb : b∈I) (hu : u∈I) (hv : v∈I)
    (y : threshold c C*ε<a^2+b^2) : 0<determinant f g a b u v := by
  rw [threshold,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at y
  unfold determinant
  linarith [h.product z i p j k ha hb hu hv,z.product h i p j k hb ha hv hu]

theorem Control.change (h : Control f I c C ε) (p : 0<C) (k : Convex ℝ I)
    (w : (0:ℝ)∈I) (ha : a∈I) {R : ℝ} (r : a^2≤R*ε) :
    |f.X a-f.X 0|≤C*(R+1)*|a| * ε := by
  apply (quadratic_abs h.dx k ha w p h.high).trans
  calc
    _ ≤ C*(R*ε+ε)*|a| := by gcongr
    _ = _ := by ring

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Control.positive
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Control.change
