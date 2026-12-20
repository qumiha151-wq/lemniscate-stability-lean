import SolitonClassification.Ray.ClockLimit

/-! # Integrating from the turning point with a controlled initial phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Run

variable {L q c : ℝ} (z : Run L q c)

def phaseScale (t : ℝ) := (z.phase t-crest)/z.R^6

theorem seed_error :
    |z.phaseScale 0| ≤ (crest - BernoulliGeometry.arc (-(π/2)))/z.R^6 := by
  have p := z.pos
  simp only [phaseScale,phase,liftPhase,intervalIntegral.integral_same,add_zero,abs_div,
    abs_of_pos (by positivity : 0 < z.R^6)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := start_bound (z.motion.K 0/rootAt z.floor (z.motion.w 0))
  rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
  linarith only [h.1]

theorem integral_error {b ε t : ℝ} (u : z.Clear b) (i : t ∈ Icc 0 b)
    (p : 0 < ε) (w : ∀ s ∈ Icc 0 b, |z.motion.clock s/z.R^6 - density s| < ε) :
    |z.phaseScale t - mass t| ≤ |z.phaseScale 0| + ε*b := by
  have y := travel (f := fun s => z.phaseScale s - mass s) (C := ε) i.1 (by
    intro s j
    have g : s ∈ Icc 0 b := ⟨j.1,j.2.trans i.2⟩
    exact ⟨_,(((z.phase_d u g).sub_const crest).div_const (z.R^6)).sub
      (mass_d s),(w _ g).le⟩)
  rw [mass_zero,sub_zero,sub_zero] at y
  have a := abs_add_le (z.phaseScale t - mass t - z.phaseScale 0) (z.phaseScale 0)
  rw [sub_add_cancel] at a
  linarith only [y,a,mul_le_mul_of_nonneg_left i.2 p.le]

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.seed_error
#print axioms ClosedSimilarity.Limits.Ray.Run.integral_error
