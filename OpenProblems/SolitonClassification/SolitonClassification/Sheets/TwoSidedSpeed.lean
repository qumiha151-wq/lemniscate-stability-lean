import SolitonClassification.Sheets.LeadingQuadratic

/-! # Explicit constants in the two-sided estimate at an inflection -/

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

def Tame (f : Track) (a ε t : ℝ) :=
  6*(a/12)*t^2-2*a*ε ≤ deriv f.X t ∧
  |deriv f.X t|≤2*a*(t^2+ε) ∧ deriv f.Y t∈Icc (a/12) (2*a)

theorem tame_speed {f : Track} {a ε t P Q : ℝ} (p : 0<a) (e : 0<ε)
    (x : deriv f.X t=P*t^2+ε*Q)
    (l : P∈Icc (a/2) (2*a)) (u : |Q|≤a) (y : deriv f.Y t∈Icc (a/2) (2*a)) :
    Tame f a ε t := by
  rw [Tame,x,abs_le]
  have h := mul_le_mul_of_nonneg_right l.1 (sq_nonneg t)
  have b := mul_le_mul_of_nonneg_right l.2 (sq_nonneg t)
  have m := mul_le_mul_of_nonneg_left (abs_le.mp u).1 e.le
  have d := mul_le_mul_of_nonneg_left (abs_le.mp u).2 e.le
  have z : 0≤a*t^2 := by positivity
  have i : 0≤a*ε := by positivity
  exact ⟨by linarith,⟨by linarith,by linarith⟩,by linarith [y.1],y.2⟩

theorem control_of_tame {f : Track} {a ε : ℝ} {I : Set ℝ} (x : Differentiable ℝ f.X)
    (y : Differentiable ℝ f.Y) (u : ∀ t∈I, Tame f a ε t) :
    Control f I (a/12) (2*a) ε :=
  ⟨x,y,fun t k => (u t k).1,fun t k => (u t k).2.1,fun t k => (u t k).2.2⟩

theorem Tame.backwards {f : Track} {a ε t : ℝ} (h : Tame f a ε (-t))
    (x : Differentiable ℝ f.X) (y : Differentiable ℝ f.Y) :
    Tame f.reverse a ε t := by
  have u : deriv f.reverse.X t=deriv f.X (-t) :=
    (Track.reverse_d (x _).hasDerivAt).deriv
  have v : deriv f.reverse.Y t=deriv f.Y (-t) :=
    (Track.reverse_d (y _).hasDerivAt).deriv
  simpa only [Tame,u,v,neg_sq] using! h

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.tame_speed
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Tame.backwards
