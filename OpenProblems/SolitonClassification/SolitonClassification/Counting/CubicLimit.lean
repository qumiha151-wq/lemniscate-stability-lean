import SolitonClassification.Counting.VerticalBalance

/-! # The two phase displacements have the same sharp, signed cubic limit. -/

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

def cubicShift (B C : ℝ) := -(3*C)/(2*B)

theorem cubicShift_ne (b : 0<B) (c : C≠0) : cubicShift B C≠0 := by
  unfold cubicShift
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) c)) (by positivity)

theorem Meeting.cubes (h : Meeting f g x y) (a : FlatSpeed f H B) (b : FlatSpeed g H B)
    (i : Tendsto x atTop (𝓝 0)) (j : Tendsto y atTop (𝓝 0)) (k : ∀ n, 0<H n)
    (m : Tendsto (fun n => H n*((f n).X 0+(g n).X 0)) atTop (𝓝 C))
    (z : VerticalBalance f g H) (w : 0<B) :
    Tendsto (fun n => H n*x n^3) atTop (𝓝 (cubicShift B C)) ∧
    Tendsto (fun n => H n*y n^3) atTop (𝓝 (cubicShift B C)) := by
  obtain ⟨P,Q,p,q,l⟩ := h.horizontal a b i j k m
  obtain ⟨U,V,u,v,r⟩ := h.balance a b i j z
  have d := (p.mul (v.pow 3)).add (q.mul (u.pow 3))
  have e : B/3*B^3+B/3*B^3≠0 := by positivity
  have t := d.eventually_ne e
  have c : (-C*B^3-B/3*0)/(B/3*B^3+B/3*B^3)=cubicShift B C := by
    unfold cubicShift
    field_simp
    ring
  constructor
  · rw [←c]
    apply (((l.mul (v.pow 3)).sub (q.mul r)).div d e).congr'
    filter_upwards [t] with n o
    rw [Pi.div_apply,div_eq_iff o]
    ring
  · rw [←c, mul_zero, sub_zero,←add_zero (-C*B^3),←mul_zero (B/3)]
    apply (((l.mul (u.pow 3)).add (p.mul r)).div d e).congr'
    filter_upwards [t] with n o
    rw [Pi.div_apply,div_eq_iff o]
    ring

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Meeting.cubes
