import SolitonClassification.Reflection.PersistingCritical

/-! # Nondegeneracy of the minimum in the physical angle graph -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Fold
open Series

theorem scale_diff {t : ℝ} (i : 0<t) :
    DifferentiableAt ℝ (fun x => K*variableRate x) t := by
  unfold variableRate
  fun_prop (disch:=positivity)

theorem second_pos {t : ℝ} (i : t∈Ioo (0:ℝ) 1) {j : ℕ}
    (h : slopeAt j t=0) (k : deriv (slopeAt j) t<0) :
    0<deriv (deriv (Series.scaled j)) t := by
  have w : deriv (Series.scaled j) =ᶠ[𝓝 t] fun x => K*variableRate x*slopeAt j x :=
    (show ∀ᶠ x in 𝓝 t, x∈Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds i).mono
      fun _ b => slope_formula b j
  have d := differentiableAt_of_deriv_ne_zero k.ne
  rw [w.deriv_eq,deriv_fun_mul (scale_diff i.1) d,h,mul_zero,zero_add]
  exact mul_pos_of_neg_of_neg (negative i) k

structure Valley (f : ℝ → ℝ) (l r c : ℝ) : Prop where
  inside : c∈Ioo l r
  continuous : ContinuousOn f (Icc l r)
  critical : deriv f c=0
  simple : 0<deriv (deriv f) c
  left : ∀ t∈Icc l r, t<c → deriv f t<0
  right : ∀ t∈Icc l r, c<t → 0<deriv f t

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.second_pos
