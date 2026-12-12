import LengthGrowth.ActualFlow.RowsWeightTime

/-! L² bounds for the unshifted forcing and for restriction after removal
of the exponential time weight. -/

open MeasureTheory

namespace LengthGrowth.RotatingFront.Rows

/-- The forcing plus the graph-domain term, with its explicit L² estimate. -/
theorem norm_right_hand_side (A : D →L[ℂ] H) (g : ℝ → H) (u : ℝ → D)
    (hg : MemLp g 2 volume) (hu : MemLp u 2 volume) :
    ∃ h : MemLp (fun t => g t + A (u t)) 2 volume,
      ‖h.toLp _‖ ≤ ‖hg.toLp _‖ + ‖A‖ * ‖hu.toLp _‖ := by
  have ha := A.comp_memLp' hu
  refine ⟨hg.add ha, ?_⟩
  change ‖hg.toLp g + ha.toLp (A ∘ u)‖ ≤ _
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ha.coeFn_toLp, hu.coeFn_toLp] with t ht hu'
  rw [ht, hu']
  exact A.le_opNorm (u t)

/-- Reapplying the weight to the restricted solution recovers the original
function on the positive half-line. This does not require the unweighted
solution to belong to L² on the full line. -/
theorem weighted_restriction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℝ) {f : ℝ → E} (hf : MemLp f 2 volume) :
    ∃ h : MemLp (fun t => Real.exp (η * t) • (Real.exp (-η * t) • f t)) 2 half,
      ‖h.toLp _‖ ≤ ‖hf.toLp _‖ := by
  have he : (fun t => Real.exp (η * t) • (Real.exp (-η * t) • f t)) = f := by
    funext t
    rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  rw [he]
  refine ⟨hf.restrict _, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hf.2.ne (eLpNorm_mono_measure f Measure.restrict_le_self)

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.norm_right_hand_side
#print axioms LengthGrowth.RotatingFront.Rows.weighted_restriction

