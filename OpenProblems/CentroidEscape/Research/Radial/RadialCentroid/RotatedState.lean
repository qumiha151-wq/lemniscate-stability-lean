import RadialCentroid.PeakProjection
import CentroidEscape.HigherRegularity

/-! # A fixed quarter turn identifies the shooting orbit with the six-variable expander field -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid

open CentroidEscape
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

/-- Rotate clockwise, so the transverse displacement is the first coordinate. -/
def orbit (s : ℝ) : State :=
  ![(p.z.x.X s).im, -(p.z.x.X s).re, (p.z.x.T s).im,
    -(p.z.x.T s).re, p.z.x.k s, p.z.x.v s]

theorem repeats : Function.Periodic (orbit p) p.length := by
  intro s
  obtain ⟨h,i,_⟩ := p.closes s
  obtain ⟨j,k,_⟩ := p.support_periods s
  rw [orbit,orbit,h,i,j,k]

theorem square (s : ℝ) : (p.z.x.T s).re ^ 2 + (p.z.x.T s).im ^ 2 = 1 := by
  simpa only [Complex.normSq_apply,← sq,p.z.x.norm_T,one_pow] using
    (Complex.sq_norm (p.z.x.T s)).symm

theorem speed (s : ℝ) : tangentSquare (orbit p s) = 1 := by
  simpa [tangentSquare,orbit,add_comm] using square p s

theorem support (s : ℝ) :
    p.z.x.F s = (p.z.x.X s).re * (p.z.x.T s).im - (p.z.x.X s).im * (p.z.x.T s).re := by
  simp [Shot.X]
  linear_combination -(p.z.x.F s) * (square p s)

theorem orbit_field (s : ℝ) : HasDerivAt (orbit p) (CentroidEscape.field (orbit p s)) s := by
  rw [hasDerivAt_pi]
  intro i
  have h := p.z.x.dT s
  have u := p.z.x.dX s
  fin_cases i <;> simp [orbit,CentroidEscape.field]
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s u
  · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s u).neg
  · apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h).congr_deriv
    simp
  · apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h).neg.congr_deriv
    simp
  · exact p.z.x.dk s
  · apply (p.z.x.dv s).congr_deriv
    rw [support p s]
    ring

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.repeats
#print axioms ClosedSimilarity.Limits.Ray.Centroid.speed
#print axioms ClosedSimilarity.Limits.Ray.Centroid.orbit_field
