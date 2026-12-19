import BernoulliFlow.EntryTrial

/-! # A dual bound independent of the higher modes of the tested curve -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

theorem rhs_Y : av (fun t => Y t*rhs t) ≤ 0.010515 := by
  unfold Y rhs barD Turning.slope
  av_ring
  norm_num

theorem curvature_offset : rms (fun t => wave t-barK t)^2 ≤ 0.015784 := by
  rw [rsq];unfold wave barK
  simp only [sq]
  av_ring
  norm_num

theorem err_fourier (t : ℝ) :
    err t=0.00001356088*co 1 t+0.00005070056*co 3 t+
      0.00048908024*co 5 t+0.00007625912*co 7 t+(-0.0007626528)*co 9 t := by
  have a := co_prod 2 1 t
  have b := co_prod 2 3 t
  have c := co_prod 2 5 t
  have d := co_prod 2 7 t
  norm_num [co_neg] at a b c d
  unfold err rhs barD Turning.slope U pot Y
  linear_combination -1.694784*(0.0581*a+0.0617*b-0.0107*c+0.0009*d)

theorem err_small : rms err ≤ 0.00065 := by
  apply (sq_le_sq₀ (rn _) (by norm_num)).mp
  rw [rsq]
  simp only [err_fourier,sq]
  av_ring
  norm_num

theorem cross (f g : ℝ → ℝ) (z : Axial f g) :
    av (fun t => f t*err t)=av (fun t => f t*rhs t)-
      0.47*av (fun t => g t*V t)+av (fun t => pot t*(f t*Y t)) := by
  have a := z.cf
  have b := av_parts z.pf (period_d Y_axial.pf Y_d) z.df V_d z.cg U_c
  have r (t : ℝ) : f t*err t=f t*rhs t+0.47*(f t*U t)+pot t*(f t*Y t) := by
    unfold err;ring
  rw [av_eq r,av_add (by fun_prop) (by fun_prop),av_add (by fun_prop) (by fun_prop),av_sm]
  linarith only [b]

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.rhs_Y
#print axioms BernoulliFlow.Entry.curvature_offset
#print axioms BernoulliFlow.Entry.err_small
#print axioms BernoulliFlow.Entry.cross
