import LengthGrowth.ActualFlow.RowsFar
import LengthGrowth.ActualFlow.RowsAnalytic

/-! Uniform weighted estimates on a compact part of the resolvent set. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows

theorem Bounds.mono {z : ℂ} {S : H →L[ℂ] D} {C B : ℝ}
    (h : Bounds z S C) (he : C ≤ B) : Bounds z S B :=
  ⟨h.full.trans he, h.zero.trans he, fun T M hM ht =>
    (h.two T M hM ht).trans (mul_le_mul_of_nonneg_right he hM)⟩

private theorem pointwise (z : ℂ) (R : H →L[ℂ] D) :
    Bounds z R (3 * ((1 + ‖z‖) * ‖R‖)) := by
  have h₁ : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  have h₂ : (1 + ‖z‖) * ‖R‖ ≤ 3 * ((1 + ‖z‖) * ‖R‖) :=
    le_mul_of_one_le_left (by positivity) (by norm_num)
  refine ⟨(le_mul_of_one_le_left (norm_nonneg R) h₁).trans h₂, ?_, ?_⟩
  · have h : ‖(coordL 0).comp R‖ ≤ ‖R‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun f =>
        (coord_norm (R f) 0).trans (R.le_opNorm f)
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans h₂
  · intro T M hM ht
    have hT : ‖T‖ ≤ 3 * M := by
      apply T.opNorm_le_bound (by positivity)
      intro d
      have hlow : lower d ≤ 3 * ‖d‖ := by
        unfold lower
        linarith only [coord_norm d 0, coord_norm d 1, coord_norm d 2]
      exact (ht d).trans ((mul_le_mul_of_nonneg_left hlow hM).trans_eq (by ring))
    have hscale : scale z ≤ 1 + ‖z‖ := by
      rw [← scale_sq z, sq]
      exact le_mul_of_one_le_right (zero_le_one.trans (scale_ge z)) (scale_ge z)
    calc
      _ ≤ (1 + ‖z‖) * (3 * M * ‖R‖) :=
        mul_le_mul hscale ((T.opNorm_comp_le R).trans
          (mul_le_mul_of_nonneg_right hT (norm_nonneg R))) (norm_nonneg _) (by positivity)
      _ = _ := by ring

private theorem continuous_norm_on {F : Type} [NormedAddCommGroup F] {f : ℂ → F}
    {s : Set ℂ} (hf : ContinuousOn f s) : ContinuousOn (fun z => ‖f z‖) s := hf.norm

theorem middle_bound {s : Set ℂ} {S : ℂ → H →L[ℂ] D} (hs : IsCompact s)
    (hS : ContinuousOn S s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ s, Bounds z (S z) C := by
  have hc : ContinuousOn (fun z => 3 * ((1 + ‖z‖) * ‖S z‖)) s :=
    continuousOn_const.mul ((continuousOn_const.add continuous_norm.continuousOn).mul
      (continuous_norm_on (F := H →L[ℂ] D) hS))
  obtain ⟨C, hC⟩ := hs.bddAbove_image hc
  refine ⟨max 0 C, le_max_left _ _, fun z hz => (pointwise z (S z)).mono ?_⟩
  exact (hC ⟨z, hz, rfl⟩).trans (le_max_right _ _)

#print axioms Bounds.mono
#print axioms middle_bound

end LengthGrowth.RotatingFront.Rows
