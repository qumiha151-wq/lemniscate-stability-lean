import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous correction of a split surjection and a Banach-space
constraint. Only the constraint space needs to be complete. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Corrector

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

private theorem half_inverse (K : Z →L[ℝ] Z) (hK : ‖K‖ ≤ 1 / 2) :
    ∃ T : Z →L[ℝ] Z, (∀ z, T z - K (T z) = z) ∧ ‖T‖ ≤ 2 := by
  let e := Units.oneSub K (show ‖K‖ < 1 by linarith only [hK])
  let T : Z →L[ℝ] Z := ↑e⁻¹
  have eq : (1 - K) * T = 1 := e.mul_inv
  have ht (z : Z) : T z - K (T z) = z := DFunLike.congr_fun eq z
  refine ⟨T, ht, T.opNorm_le_bound (by norm_num) ?_⟩
  intro z
  have h : ‖T z‖ ≤ ‖z‖ + ‖K (T z)‖ := by
    calc
      _ = ‖z + K (T z)‖ := by rw [← sub_eq_iff_eq_add.mp (ht z)]
      _ ≤ _ := norm_add_le _ _
  linarith only [h, K.le_of_opNorm_le hK (T z)]

/-- Correct the residual in the kernel of L. The two data norms retain
their different dependence on the scale r. -/
theorem right_inverse_vector (L : X →L[ℝ] Y) (R : Y →L[ℝ] X) (β : X →L[ℝ] Z)
    (V : Z →L[ℝ] X) (M r : ℝ)
    (hLR : L.comp R = ContinuousLinearMap.id ℝ Y)
    (hβV : β.comp V = ContinuousLinearMap.id ℝ Z)
    (hM : 0 ≤ M) (hr : 0 < r) (hR : ‖R‖ ≤ M) (hβ : ‖β‖ ≤ M * r)
    (hV : r * ‖V‖ ≤ M) (hLV : r * ‖L.comp V‖ ≤ 1)
    (hsmall : M ^ 2 * r * ‖L.comp V‖ ≤ 1 / 2) :
    ∃ S : (Y × Z) →L[ℝ] X, ∀ f h, L (S (f, h)) = f ∧ β (S (f, h)) = h ∧
      ‖S (f, h)‖ ≤ (M + 4 * M ^ 3) * ‖f‖ + 4 * M * ‖h‖ / r := by
  have lr (f : Y) : L (R f) = f := DFunLike.congr_fun hLR f
  have bv (z : Z) : β (V z) = z := DFunLike.congr_fun hβV z
  have rb (f : Y) : ‖R f‖ ≤ M * ‖f‖ := R.le_of_opNorm_le hR f
  have br (f : Y) : ‖β (R f)‖ ≤ M ^ 2 * r * ‖f‖ := by
    calc
      _ ≤ M * r * ‖R f‖ := β.le_of_opNorm_le hβ _
      _ ≤ M * r * (M * ‖f‖) := mul_le_mul_of_nonneg_left (rb f) (by positivity)
      _ = _ := by ring
  let K := β.comp (R.comp (L.comp V))
  have hK : ‖K‖ ≤ 1 / 2 := by
    apply K.opNorm_le_bound (by norm_num)
    intro z
    calc
      _ ≤ M ^ 2 * r * ‖(L.comp V) z‖ := br _
      _ ≤ M ^ 2 * r * (‖L.comp V‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left ((L.comp V).le_opNorm z) (by positivity)
      _ ≤ 1 / 2 * ‖z‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  obtain ⟨T, ht, hT⟩ := half_inverse K hK
  let W := V - R.comp (L.comp V)
  have lw (z : Z) : L (W z) = 0 := by
    change L (V z - R (L (V z))) = 0
    rw [map_sub, lr, sub_self]
  have bw (z : Z) : β (W (T z)) = z := by
    change β (V (T z) - R (L (V (T z)))) = z
    rw [map_sub, bv]
    exact ht z
  have hw : ‖W‖ ≤ 2 * M / r := by
    rw [le_div_iff₀ hr, mul_comm ‖W‖]
    calc
      _ ≤ r * (‖V‖ + ‖R.comp (L.comp V)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr.le
      _ ≤ r * (‖V‖ + M * ‖L.comp V‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl ((R.opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))) hr.le
      _ ≤ _ := by linarith only [hV, mul_le_mul_of_nonneg_left hLV hM]
  let P := R.comp (ContinuousLinearMap.fst ℝ Y Z)
  let Q := T.comp (ContinuousLinearMap.snd ℝ Y Z - β.comp P)
  refine ⟨P + W.comp Q, fun f h => ?_⟩
  change L (R f + W (T (h - β (R f)))) = f ∧
    β (R f + W (T (h - β (R f)))) = h ∧
    ‖R f + W (T (h - β (R f)))‖ ≤ _
  refine ⟨by rw [map_add, lr, lw, add_zero], by rw [map_add, bw, add_sub_cancel], ?_⟩
  have hq : ‖T (h - β (R f))‖ ≤ 2 * (‖h‖ + M ^ 2 * r * ‖f‖) := by
    apply (T.le_of_opNorm_le hT _).trans
    exact mul_le_mul_of_nonneg_left ((norm_sub_le h _).trans
      (add_le_add le_rfl (br f))) (by norm_num)
  apply (norm_add_le _ _).trans
  apply (add_le_add (rb f) ((W.le_of_opNorm_le hw _).trans
    (mul_le_mul_of_nonneg_left hq (by positivity)))).trans
  exact le_of_eq (by field_simp; ring)

end LengthGrowth.RotatingFront.Corrector

#print axioms LengthGrowth.RotatingFront.Corrector.right_inverse_vector

