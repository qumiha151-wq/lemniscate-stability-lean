import SolitonClassification.Sheets.FoldControl

/-! # A center displacement rules out all small or negative determinants -/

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

variable {f g : Track} {I : Set ℝ} {a b u v c C ε : ℝ}

theorem Hit.center (w : Hit f g a b) : |f.X 0+g.X 0|≤|f.X a-f.X 0|+|g.X b-g.X 0| := by
  rw [←abs_neg (f.X 0+g.X 0),show -(f.X 0+g.X 0)=(f.X a-f.X 0)+(g.X b-g.X 0)
    by linarith [w.1]]
  exact abs_add_le ..

theorem Hit.away (y : Hit f g a b) (h : Control f I c C ε) (z : Control g I c C ε)
    (p : 0<C) (k : Convex ℝ I) (w : (0:ℝ)∈I) (ha : a∈I) (hb : b∈I)
    {R : ℝ} (d : C*(R+1)*(|a| + |b|)*ε < |f.X 0+g.X 0|) : R*ε<a^2+b^2 := by
  by_contra! j
  have x := h.change p k w ha (R:=R) (by linarith [sq_nonneg b])
  have v := z.change p k w hb (R:=R) (by linarith [sq_nonneg a])
  linarith [y.center]

def SimpleAt (f g : Track) (I : Set ℝ) (a b : ℝ) :=
  0<determinant f g a b a b ∧ ∀ u∈I, ∀ v∈I, Hit f g u v → u=a ∧ v=b

theorem Hit.simple (y : Hit f g a b) (ha : a∈I) (hb : b∈I)
    (d : ∀ u∈I, ∀ v∈I, 0<determinant f g a b u v) :
    SimpleAt f g I a b :=
  ⟨d _ ha _ hb,fun u i v j h => y.same h (d u i v j).ne'⟩

theorem Hit.flat (y : Hit f g a b) (h : Control f I c C ε) (z : Control g I c C ε)
    (i : 0<c) (p : 0<C) (j : 0<ε) (k : Convex ℝ I)
    (w : (0:ℝ)∈I) (ha : a∈I) (hb : b∈I)
    (d : C*(threshold c C+1)*(|a| + |b|)*ε < |f.X 0+g.X 0|) :
    SimpleAt f g I a b :=
  y.simple ha hb fun _ hu _ hv =>
    h.positive z i p j k ha hb hu hv (y.away h z p k w ha hb d)

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Hit.flat
