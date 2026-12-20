import SolitonClassification.Limits.PhysicalIntegral

/-! # A global smooth formula for the argument of a stretched unit circle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Bearing
variable {t : ℝ} (d : 0<t)

def forward (t x : ℝ) := cos x^2+t*sin x^2
def side (t x : ℝ) := (t-1)*sin x*cos x
def beta (t x : ℝ) := x+arctan (side t x/forward t x)

theorem zero (t : ℝ) : beta t 0=0 := by simp [beta,side]

theorem half (t : ℝ) (k : ℕ) : beta t (k*π)=k*π := by
  simp [beta,side,Real.sin_nat_mul_pi]

theorem quarter (t : ℝ) : beta t (π/2)=π/2 := by simp [beta,side]

theorem length (t x : ℝ) :
    forward t x^2+side t x^2=ovalWeight t x^2 := by
  rw [weight_sq,side,forward]
  linear_combination (cos x^2+t^2*sin x^2)*cos_sq_add_sin_sq x

include d

theorem pos (x : ℝ) : 0<forward t x := by
  have u := sin_sq_add_cos_sq x
  rw [forward]
  rcases (sq_nonneg (sin x)).eq_or_lt with k|k
  · rw [←k];linarith only [u,k]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos d k)

theorem weight (x : ℝ) : 0<ovalWeight t x := by
  have u := add_pos_of_pos_of_nonneg (sq_pos_of_pos (pos d x)) (sq_nonneg (side t x))
  rw [length] at u
  have v : 0≤ovalWeight t x := Real.sqrt_nonneg _
  nlinarith only [u,v]

theorem smooth (x : ℝ) :
    ContDiffAt ℝ ω (fun q : ℝ × ℝ => beta q.1 q.2) (t,x) := by
  have v : forward (t,x).1 (t,x).2≠0 := (pos d x).ne'
  exact contDiffAt_snd.add (Real.contDiff_arctan.contDiffAt.comp _
    ((by unfold side;fun_prop : ContDiffAt ℝ ω (fun q : ℝ × ℝ => side q.1 q.2) (t,x)).div
      (by unfold forward;fun_prop : ContDiffAt ℝ ω (fun q : ℝ × ℝ => forward q.1 q.2) (t,x)) v))

end Bearing

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Bearing.zero
#print axioms ClosedSimilarity.Limits.Selected.Bearing.half
#print axioms ClosedSimilarity.Limits.Selected.Bearing.quarter
#print axioms ClosedSimilarity.Limits.Selected.Bearing.length
#print axioms ClosedSimilarity.Limits.Selected.Bearing.pos
#print axioms ClosedSimilarity.Limits.Selected.Bearing.weight
#print axioms ClosedSimilarity.Limits.Selected.Bearing.smooth
