import LengthGrowth.TwoEnds.TailPairing

/-! # Bounded linear integration into the space of continuous offsets -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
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

variable {p q : Speed}

theorem position_bound (k : 0 < η) (p : Speed) (t : ℝ) :
    ‖position η p t‖ ≤ (sqrt η)⁻¹ * ‖p‖ := by
  have e : ‖tail k 0 - tail k (max t 0)‖ ≤ ‖tail k 0‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (tail k 0) (tail k (max t 0)),tail_ae k 0,
      tail_ae k (max t 0),half_pos] with s h u v hs
    rw [h,Pi.sub_apply,u,v,indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs)]
    by_cases r : s ∈ Ioi (max t 0)
    · rw [indicator_of_mem r,sub_self,norm_zero]
      positivity
    · rw [indicator_of_notMem r,sub_zero]
  rw [position_eq k]
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact e.trans_eq (by simp [tail_norm k (le_refl (0:ℝ)),fade])

abbrev Offset := BoundedContinuousFunction ℝ ℝ

def integrate (k : 0 < η) : Speed →L[ℝ] Offset := by
  let T : Speed →ₗ[ℝ] Offset := {
    toFun := fun p => BoundedContinuousFunction.mkOfBound ⟨position η p,position_cont k p⟩
      ((sqrt η)⁻¹ * ‖p‖ + (sqrt η)⁻¹ * ‖p‖) (fun x y =>
        (dist_le_norm_add_norm _ _).trans (add_le_add (position_bound k p x) (position_bound k p y)))
    map_add' := by
      intro p q
      apply BoundedContinuousFunction.ext
      intro t
      change position η (p+q) t = position η p t + position η q t
      rw [position_eq k,position_eq k p,position_eq k q,inner_add_right]
    map_smul' := by
      intro r p
      apply BoundedContinuousFunction.ext
      intro t
      change position η (r • p) t = r * position η p t
      rw [position_eq k,position_eq k p,inner_smul_right] }
  exact T.mkContinuous (sqrt η)⁻¹ fun p =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (position_bound k p)

theorem integrate_apply (k : 0 < η) (p : Speed) (t : ℝ) : integrate k p t = position η p t := rfl

theorem integrate_bound (k : 0 < η) : ‖integrate k‖ ≤ (sqrt η)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (position_bound k p)

theorem position_diff (k : 0 < η) (p q : Speed) (t : ℝ) :
    |position η p t - position η q t| ≤ (sqrt η)⁻¹ * ‖p-q‖ := by
  rw [← integrate_apply k,← integrate_apply k q,
    ← BoundedContinuousFunction.sub_apply,← map_sub,← Real.norm_eq_abs]
  exact position_bound k _ _

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.position_bound
#print axioms LengthGrowth.TwoEnds.Motion.integrate_bound
#print axioms LengthGrowth.TwoEnds.Motion.position_diff
