import LengthGrowth.ActualFlow.ScaleLoad
import LengthGrowth.ActualFlow.ScaleSource

/-! At zero length offset and zero perturbation the exact source is the
residual of the truncated profile, including its moving cutoff term. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

theorem seed_zero {a : Profile} (h : Matching.Front a) {L : ℝ → ℝ} {t : ℝ}
    (hL : 1 ≤ L t) : scaleSource a (L t) 0 0 = baseForce a L t := by
  have hr : restore a (L t) 0 0 = truncated a (L t) := by
    rw [restore_eq, add_zero, show physical (stretch (L t) 0) 0 = 0 from rfl, add_zero]
  funext x
  have hz : referenceOp a (L t) 0 x = 0 := by
    simp [referenceOp, Quarter.farOperator, Quarter.linearized, Quarter.variation]
  have hs : ContDiff ℝ 4 (0 : ℝ → ℝ) := contDiff_const
  have hi := source_identity (L := L t) (b := 0) h (by simpa using hL) hs rfl x
  simpa [hz, driftEnd, hr, stretch, baseForce] using hi

#print axioms seed_zero

end LengthGrowth.RotatingFront.Rows.Join
