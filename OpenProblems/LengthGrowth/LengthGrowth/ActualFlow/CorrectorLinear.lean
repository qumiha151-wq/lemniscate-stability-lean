import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace LengthGrowth.RotatingFront.Corrector

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Add a scalar constraint to a split surjection. A trial vector normalized
for the constraint is projected into the kernel before correcting the data.
The two parts of the estimate keep their different dependence on the scale. -/
theorem right_inverse (L : X →L[ℝ] Y) (R : Y →L[ℝ] X) (α : X →L[ℝ] ℝ)
    (v : X) (M r : ℝ) (hLR : L.comp R = ContinuousLinearMap.id ℝ Y)
    (hM : 0 ≤ M) (hr : 0 < r) (hR : ‖R‖ ≤ M) (hα : ‖α‖ ≤ M*r)
    (hv : α v = 1) (hvM : r*‖v‖ ≤ M) (hLv : r*‖L v‖ ≤ 1)
    (hsmall : M^2*r*‖L v‖ ≤ 1/2) :
    ∃ S : (Y × ℝ) →L[ℝ] X, ∀ f h, L (S (f,h)) = f ∧ α (S (f,h)) = h ∧
      ‖S (f,h)‖ ≤ (M+4*M^3)*‖f‖ + 4*M*|h|/r := by
  have lr (f : Y) : L (R f) = f := DFunLike.congr_fun hLR f
  have rb (f : Y) : ‖R f‖ ≤ M*‖f‖ := R.le_of_opNorm_le hR f
  have ab (f : Y) : |α (R f)| ≤ M^2*r*‖f‖ := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ M*r*‖R f‖ := α.le_of_opNorm_le hα _
      _ ≤ M*r*(M*‖f‖) := mul_le_mul_of_nonneg_left (rb f) (by positivity)
      _ = _ := by ring
  let w := v - R (L v)
  have lw : L w = 0 := by rw [show w = v - R (L v) from rfl,map_sub,lr,sub_self]
  have aw : 1/2 ≤ α w := by
    unfold w
    rw [map_sub,hv]
    linarith only [(le_abs_self _).trans ((ab (L v)).trans hsmall)]
  have ap : 0 < α w := lt_of_lt_of_le (by norm_num) aw
  have wb : ‖w‖ ≤ 2*M/r := by
    rw [le_div_iff₀ hr,mul_comm ‖w‖]
    calc
      _ ≤ r*(‖v‖ + ‖R (L v)‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr.le
      _ ≤ r*(‖v‖ + M*‖L v‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (rb _)) hr.le
      _ ≤ _ := by linarith only [hvM,mul_le_mul_of_nonneg_left hLv hM]
  let F := R.comp (ContinuousLinearMap.fst ℝ Y ℝ)
  let q := (α w)⁻¹ • (ContinuousLinearMap.snd ℝ Y ℝ - α.comp F)
  let S := F + q.smulRight w
  refine ⟨S,fun f h => ?_⟩
  have eq : S (f,h) = R f + ((h-α (R f))/(α w)) • w := by
    rw [div_eq_inv_mul]
    rfl
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · rw [map_add,map_smul,lr,lw,smul_zero,add_zero]
  · rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ ap.ne',add_sub_cancel]
  · have qb : |(h-α (R f))/(α w)| ≤ 2*(|h|+M^2*r*‖f‖) := by
      rw [abs_div,abs_of_pos ap,div_le_iff₀ ap]
      calc
        _ ≤ |h| + |α (R f)| := abs_sub _ _
        _ ≤ |h| + M^2*r*‖f‖ := add_le_add le_rfl (ab _)
        _ = 2*(|h|+M^2*r*‖f‖)*(1/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left aw (by positivity)
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    apply (add_le_add (rb f) (mul_le_mul qb wb (norm_nonneg _) (by positivity))).trans
    exact le_of_eq (by field_simp; ring)

end LengthGrowth.RotatingFront.Corrector
#print axioms LengthGrowth.RotatingFront.Corrector.right_inverse
