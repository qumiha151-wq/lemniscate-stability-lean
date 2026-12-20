import SolitonClassification.Counting.MovingCubic

/-! # At a meeting the two vertical displacements determine the same scaled cube. -/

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

namespace Counting
open Series

open LocalArc

variable {f g : ℕ → Track} {x y H : ℕ → ℝ} {B C : ℝ}

def Meeting (f g : ℕ → Track) (x y : ℕ → ℝ) :=
  ∀ᶠ n in atTop, Hit (f n) (g n) (x n) (y n)

def VerticalBalance (f g : ℕ → Track) (H : ℕ → ℝ) :=
  ∃ C, Tendsto (fun n => H n*((f n).Y 0-(g n).Y 0)) atTop (𝓝 C)

theorem Meeting.balance (h : Meeting f g x y) (a : FlatSpeed f H B) (b : FlatSpeed g H B)
    (i : Tendsto x atTop (𝓝 0)) (j : Tendsto y atTop (𝓝 0))
    (k : VerticalBalance f g H) :
    ∃ U V : ℕ → ℝ, Tendsto U atTop (𝓝 B) ∧ Tendsto V atTop (𝓝 B) ∧
      Tendsto (fun n => H n*((V n*y n)^3-(U n*x n)^3)) atTop (𝓝 0) := by
  obtain ⟨U,u,p⟩ := a.along_y i
  obtain ⟨V,v,q⟩ := b.along_y j
  obtain ⟨C,w⟩ := k
  have m := v.mul j
  have r := u.mul i
  rw [mul_zero] at m r
  have l := w.mul (((m.pow 2).add (m.mul r)).add (r.pow 2))
  norm_num at l
  refine ⟨U,V,u,v,l.congr' ?_⟩
  filter_upwards [p,q,h] with n e d t
  have z : (f n).Y 0-(g n).Y 0=V n*y n-U n*x n := by linarith [t.2]
  rw [z]
  ring

theorem Meeting.horizontal (h : Meeting f g x y) (a : FlatSpeed f H B) (b : FlatSpeed g H B)
    (i : Tendsto x atTop (𝓝 0)) (j : Tendsto y atTop (𝓝 0)) (k : ∀ n, 0<H n)
    (m : Tendsto (fun n => H n*((f n).X 0+(g n).X 0)) atTop (𝓝 C)) :
    ∃ P Q : ℕ → ℝ, Tendsto P atTop (𝓝 (B/3)) ∧ Tendsto Q atTop (𝓝 (B/3)) ∧
      Tendsto (fun n => P n*(H n*x n^3)+Q n*(H n*y n^3)) atTop (𝓝 (-C)) := by
  obtain ⟨P,_,p,u,e⟩ := a.along_x k i
  obtain ⟨Q,_,q,v,d⟩ := b.along_x k j
  have w := (m.neg.sub u).sub v
  rw [sub_zero,sub_zero] at w
  refine ⟨P,Q,p,q,w.congr' ?_⟩
  filter_upwards [h,e,d] with n z r s
  linarith [congrArg (H n*·) z.1]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Meeting.balance
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Meeting.horizontal
