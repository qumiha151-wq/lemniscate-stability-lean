import BernoulliFlow.EntryPotential

/-! # A spectral bound retaining the favorable first cosine coefficient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

variable {f g : ℝ → ℝ} (z : Axial f g)
include z

theorem modulation :
    firstC f^2/4-rms (high f)*rms (low f)-rms (high f)^2 ≤
      av (fun t => co 2 t*f t^2) := by
  have h := high_c z.cf
  have j := (abs_le.mp (side_link (firstC f) (secondC f) (secondS f)
    h z.h_mean z.h_one)).1
  have b : -(rms (high f)^2) ≤ av (fun t => co 2 t*high f t^2) := by
    rw [rsq,←av_neg]
    apply av_le (by fun_prop) (by fun_prop)
    intro t
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (co_b 2 t)).1 (sq_nonneg (high f t))]
  have i (t : ℝ) : co 2 t*f t^2 = co 2 t*low f t^2+
      high f t*(2*co 2 t*low f t)+co 2 t*high f t^2 := by
    unfold high;ring
  rw [av_eq i,av_add (by fun_prop) (by fun_prop),av_add (by fun_prop) (by fun_prop)]
  unfold low
  rw [side_square]
  linarith only [b,j]

theorem pos :
    av (fun t => pot t*f t^2)+0.08*rms f^2 ≤ 0.47*rms g^2 := by
  have a := z.cf
  have d (t : ℝ) : pot t*f t^2=0.7979608*f t^2-1.694784*(co 2 t*f t^2) := by
    unfold pot;ring
  have b : firstC f^2 ≤ 2*rms (low f)^2 := by
    rw [low,band_r]
    linarith only [sq_nonneg (secondC f),sq_nonneg (secondS f)]
  rw [av_eq d,av_sub (by fun_prop) (by fun_prop),av_sm,av_sm,←rsq]
  linarith only [z.mass,z.principal,modulation z,b,sq_nonneg (rms (high f)),
    sq_nonneg (rms (low f)),sq_nonneg (0.66*rms (low f)-1.285*rms (high f))]

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.modulation
#print axioms BernoulliFlow.Entry.pos
