import LengthGrowth.ActualFlow.EdgeDomain

/-! The even graph domain is invariant under projection onto the real
subspace. The constant-coefficient operator preserves this real structure. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Edge

private theorem real_member (d : E) : (fun i => realH (d.val i)) ∈ evenDomain := by
  have hb (i : Fin 4) :
      boundary (fun j => realH (d.val j)) i = Complex.ofReal (boundary d.val i).re :=
    rep_realH _ _ (d.property.1 i) 0 le_rfl
  refine ⟨fun i => ?_, by rw [hb, d.property.2.1]; simp, by rw [hb, d.property.2.2]; simp⟩
  filter_upwards [half_pos, d.property.1 i, realH_ae (d.val i.castSucc)] with s hs he hu
  rw [rep_realH _ _ (d.property.1 i) s hs.le, he, hu]

def realE : E →L[ℝ] E :=
  (ContinuousLinearMap.pi fun i => realH.comp ((coord i).restrictScalars ℝ)).codRestrict
    (evenDomain.restrictScalars ℝ) real_member

theorem realE_val (d : E) (i : Fin 5) : (realE d).val i = realH (d.val i) := rfl

theorem realE_realE (d : E) : realE (realE d) = realE d :=
  Subtype.ext (funext fun i => realH_realH (d.val i))

theorem realE_bound : ‖realE‖ ≤ 1 := by
  apply realE.opNorm_le_bound zero_le_one
  intro d
  rw [one_mul]
  change ‖(realE d).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [realE_val]
  exact (realH.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) realH_bound).trans
    (coord_bound d i))

private theorem real_smul (r : ℝ) (v : H) :
    realH ((r : ℂ) • v) = (r : ℂ) • realH v := by
  change realH (algebraMap ℝ ℂ r • v) = algebraMap ℝ ℂ r • realH v
  rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_smul]

theorem even_real (d : E) : realH (evenA d) = evenA (realE d) := by
  change realH (-d.val 4 - (5/2:ℂ) • d.val 2 - (2:ℂ) • d.val 0) =
    -(realE d).val 4 - (5/2:ℂ) • (realE d).val 2 - (2:ℂ) • (realE d).val 0
  rw [show (5/2:ℂ) = ((5/2:ℝ):ℂ) by norm_num, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num]
  simp only [realE_val, map_sub, map_neg, real_smul]

#print axioms realE_val
#print axioms realE_realE
#print axioms realE_bound
#print axioms even_real

end LengthGrowth.RotatingFront.Rows.Edge
