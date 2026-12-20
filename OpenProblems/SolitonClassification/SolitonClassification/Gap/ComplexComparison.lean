import SolitonClassification.Gap.MeasuredDefect

/-! # Endpoint comparison against an increasing real clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

theorem ordered_interval {f g u v : ℝ → ℝ} {A x y : ℝ}
    (d : ∀ t, HasDerivAt f (u t) t) (e : ∀ t, HasDerivAt g (v t) t)
    (h : ∀ t ∈ Icc x y, u t≤A*v t) (a : x≤y) :
    f y-f x≤A*(g y-g x) := by
  have m (t : ℝ) : HasDerivAt (fun t => A*g t-f t) (A*v t-u t) t :=
    ((e t).const_mul A).sub (d t)
  have p : MonotoneOn (fun t => A*g t-f t) (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (m t).continuousAt.continuousWithinAt
    · exact fun t _ => (m t).differentiableAt.differentiableWithinAt
    · intro t b
      rw [(m t).deriv]
      exact sub_nonneg.mpr (h t (interior_subset b))
  linarith only [p (left_mem_Icc.mpr a) (right_mem_Icc.mpr a) a]

theorem complex_interval {F f : ℝ → ℂ} {g v : ℝ → ℝ} {A x y : ℝ}
    (d : ∀ t, HasDerivAt F (f t) t) (e : ∀ t, HasDerivAt g (v t) t)
    (h : ∀ t ∈ Icc x y, ‖f t‖≤A*v t) (a : x≤y) :
    ‖F y-F x‖≤A*(g y-g x) := by
  let z := F y-F x
  have b : 0≤A*(g y-g x) := by
    have q (t : ℝ) := hasDerivAt_const t (0:ℝ)
    simpa only [sub_self] using ordered_interval q e
      (A := A) (fun t p => (norm_nonneg _).trans (h t p)) a
  by_cases i : z=0
  · exact (show ‖z‖≤_ by rw [i,norm_zero];exact b)
  have m (t) : HasDerivAt (fun r => (conj z*F r).re) (conj z*f t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((d t).const_mul _)
  have p (t) (l : t ∈ Icc x y) : (conj z*f t).re ≤ ‖z‖*A*v t := by
    apply (le_abs_self _).trans
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,Complex.norm_conj,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h t l) (norm_nonneg _)
  have r := ordered_interval m e p a
  rw [←Complex.sub_re,←mul_sub,mul_comm (conj z),Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,sq,mul_assoc] at r
  exact le_of_mul_le_mul_left r (norm_pos_iff.mpr i)

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.complex_interval
