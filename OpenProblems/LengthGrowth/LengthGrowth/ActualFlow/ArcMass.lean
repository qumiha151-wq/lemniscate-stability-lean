import LengthGrowth.ActualFlow.ArcStart
import LengthGrowth.ActualFlow.ArcAdjust

/-! Uniform L¹ estimates for the initial correction in terms of the
weighted source and the two scalar input values. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join
open Corrector

set_option maxHeartbeats 750000

def amp (K D M N : ℝ) := (1+M+(2+D)*N)*K

variable {R M N D C : ℝ} {w v : ℝ → ℝ}

private theorem input_bound (hR : 1 ≤ R) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hD : 0 ≤ D) (hC : |C| ≤ 1+D)
    (S : Input →L[ℝ] (Fields × Targets)) (U : Input →L[ℝ] (Fin 3 → H)) {K : ℝ}
    (hs : ∀ g h, ‖(S (g,h)).1‖ + ‖U (g,h)‖ + ‖(S (g,h)).2‖ / Real.sqrt R ≤
      K * (‖g‖ + ‖h‖ / Real.sqrt R)) (I : Input) :
    Real.sqrt R * ‖U I‖ + (M+(1+|C|)*N) * ‖(S I).2‖ ≤ amp K D M N * magnitude R I := by
  have hp : 0 < Real.sqrt R := Real.sqrt_pos.mpr (zero_lt_one.trans_le hR)
  have h : Real.sqrt R * ‖U I‖ + ‖(S I).2‖ ≤ K * magnitude R I := by
    have hr : ‖U I‖ + ‖(S I).2‖ / Real.sqrt R ≤
        K * (‖I.1‖ + ‖I.2‖ / Real.sqrt R) :=
      (add_le_add (le_add_of_nonneg_left (norm_nonneg (S I).1)) le_rfl).trans (hs I.1 I.2)
    have e := mul_le_mul_of_nonneg_left hr hp.le
    rw [mul_add, mul_div_cancel₀ _ hp.ne', mul_left_comm _ K, mul_add (Real.sqrt R),
      mul_div_cancel₀ _ hp.ne'] at e
    exact e
  let A := 1 + M + (2+D)*N
  have ha : 1 ≤ A := by
    unfold A
    exact (le_add_of_nonneg_right hM).trans (le_add_of_nonneg_right (by positivity))
  have hb : M+(1+|C|)*N ≤ A := by
    unfold A
    exact add_le_add (le_add_of_nonneg_left zero_le_one)
      (mul_le_mul_of_nonneg_right (by linarith) hN)
  calc
    _ ≤ A * (Real.sqrt R * ‖U I‖) + A * ‖(S I).2‖ :=
      add_le_add (le_mul_of_one_le_left (by positivity) ha)
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    _ ≤ A * (K * magnitude R I) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h (zero_le_one.trans ha)
    _ = _ := (mul_assoc _ _ _).symm

theorem arc_mass (hR : 1 ≤ R) (hM : 0 ≤ M) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hC : |C| ≤ 1+D) (hw : UnitMass R M w) (hv : Normalized R N v)
    (ω : ℝ) (S : Input →L[ℝ] (Fields × Targets)) (U : Input →L[ℝ] (Fin 3 → H)) {K : ℝ}
    (hs : ∀ g h, ‖(S (g,h)).1‖ + ‖U (g,h)‖ + ‖(S (g,h)).2‖ / Real.sqrt R ≤
      K * (‖g‖ + ‖h‖ / Real.sqrt R)) (I : Input) :
    massNorm R (arcStart R ω C w v S U I) ≤ amp K D M N * magnitude R I :=
  (start_bound hR hM hN hw hv ω C (U I) (S I).2).trans
    (input_bound hR hM hN hD hC S U hs I)

theorem arc_diff_mass (hR : 1 ≤ R) (hM : 0 ≤ M) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hC : |C| ≤ 1+D) (hw : UnitMass R M w) (hv : Normalized R N v)
    (ω : ℝ) (S : Input →L[ℝ] (Fields × Targets)) (U : Input →L[ℝ] (Fin 3 → H)) {K : ℝ}
    (hs : ∀ g h, ‖(S (g,h)).1‖ + ‖U (g,h)‖ + ‖(S (g,h)).2‖ / Real.sqrt R ≤
      K * (‖g‖ + ‖h‖ / Real.sqrt R)) (I J : Input) :
    massNorm R (arcStart R ω C w v S U I - arcStart R ω C w v S U J) ≤
      amp K D M N * magnitude R (I-J) :=
  (arcStart_diff_bound hR hM hN hw hv ω C S U I J).trans
    (input_bound hR hM hN hD hC S U hs (I-J))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.arc_mass
#print axioms LengthGrowth.RotatingFront.Rows.Join.arc_diff_mass

