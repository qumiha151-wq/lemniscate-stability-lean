import SolitonClassification.Limits.IntegratedDrift

/-! # The normalized change on a pure arc has exactly the averaged limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

open Averaging
namespace Approach
variable {p : ℕ → Arc} {m : ℕ → ℝ → ℝ} {z : Slow} (h : Approach p m z)
include h

omit h in
theorem change (q : Arc) (m : ℝ → ℝ) (ε : ℝ)
    (d : ∀ t, q.Follows ε t (m t) 0 0) (r : q.Regular) (c : Continuous m) (s t : ℝ) :
    (q.argument ε t-q.argument ε s)/(ε:ℂ)^2=
      ∫ y in s..t, ((m y/q.w y:ℝ):ℂ)*q.remainder y := by
  have i := (d 0).ep
  have a (y : ℝ) : HasDerivAt (fun y => q.argument ε y/(ε:ℂ)^2)
      (((m y/q.w y:ℝ):ℂ)*q.remainder y) y := by
    apply ((q.unforced (d y) rfl rfl).div_const _).congr_deriv
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr i.ne']
  rw [sub_div,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => a y) (((Complex.continuous_ofReal.comp
      (c.div r.cw fun y => (r.live y).ne')).mul (q.remainder_cont r)).intervalIntegrable _ _)]

theorem pure_limit {ε : ℕ → ℝ} (a : Tendsto ε atTop (𝓝 0))
    (d : ∀ n t, (p n).Follows (ε n) t (m n t) 0 0)
    (r : ∀ n, (p n).Regular) (c : ∀ n, Continuous (m n))
    {u v : ℕ → ℝ} {s t : ℝ} (i : Tendsto u atTop (𝓝 s)) (j : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun n => ((p n).argument (ε n) (v n)-(p n).argument (ε n) (u n))/(ε n:ℂ)^2)
      atTop (𝓝 (∫ y in s..t, z.density y)) :=
  (h.drift_limit a (ex:=fun _ _ => 0) (ey:=fun _ _ => 0) d r c i j).congr
    fun n => (change _ _ _ (d n) (r n) (c n) _ _).symm

end Approach

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Approach.change
#print axioms ClosedSimilarity.Limits.Selected.Approach.pure_limit
