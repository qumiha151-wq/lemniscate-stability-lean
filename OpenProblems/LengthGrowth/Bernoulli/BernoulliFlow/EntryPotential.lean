import BernoulliFlow.EntryTube

/-! # One-sided quadratic control of the closure error -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

def pot (t : ℝ) := 0.97*2.184*(0.21-0.8*co 2 t+0.5/3)

@[fun_prop] theorem pot_c : Continuous pot := by unfold pot;fun_prop

theorem recoil (x y : ℝ) (h : |y| ≤ 0.5) :
    -(cos x/2+0.5/6)*y^2 ≤ cos (x+y)-cos x+sin x*y := by
  have p (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1*cos (x+t*y) ≤ cos x+0.5*t := by
    have k := (abs_le.mp (abs_cos_sub_cos_le (x+t*y) x)).2
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1] at k
    linarith only [k,mul_le_mul_of_nonneg_left h ht.1]
  simpa only [one_mul] using cos_support x y 1 (cos x) 0.5 p

theorem source {θ k : ℝ → ℝ} (z : Aligned θ k) :
    rms k^2-2.8481312674+2*0.97*av (fun t => (θ t-ang t)*Turning.slope t) ≤
    0.02814+av (fun t => pot t*(θ t-ang t)^2) := by
  have c := z.cf
  have l (t : ℝ) :
      -(pot t*(θ t-ang t)^2) ≤
      2*0.97*2.184*(cos (θ t)-cos (ang t)+sin (ang t)*(θ t-ang t)) := by
    have i := recoil (ang t) (θ t-ang t) ((tube z).2 t)
    rw [add_sub_cancel] at i
    unfold pot
    linarith only [i,mul_le_mul_of_nonneg_right (explicit_reference.major t)
      (sq_nonneg (θ t-ang t))]
  have a := av_le (f:=fun t => -(pot t*(θ t-ang t)^2))
    (g:=fun t => 2*0.97*2.184*(cos (θ t)-cos (ang t)+sin (ang t)*(θ t-ang t)))
    (by fun_prop) (by fun_prop) l
  rw [av_neg,av_sm,av_add (by fun_prop) (by fun_prop),
      av_sub (by fun_prop) (by fun_prop),z.close] at a
  have i := (abs_le.mp (explicit_reference.test (c.fun_sub ang_c))).2
  linarith only [z.cap,a,i,(tube z).1,(abs_le.mp explicit_reference.closure).1]

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.recoil
#print axioms BernoulliFlow.Entry.source
