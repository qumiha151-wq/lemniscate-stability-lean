import SolitonClassification.Turning.Tracking

/-! # Phase of the first harmonic under the larger bending cap -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

/-- Aligned tangent angle. The only geometric inputs are closure and a bending cap. -/
structure Aligned (θ k : ℝ → ℝ) : Prop extends Axial θ k where
  sign : firstC θ ≤ 0
  close : av (fun t => cos (θ t)) = 0
  cap : rms k^2 ≤ 2.87445

theorem align {θ k : ℝ → ℝ} (h : ClosedAngle θ k) (cap : rms k^2 ≤ 2.87445) :
    ∃ a : ℝ, Aligned (fun t => θ (t+a) - av θ) (fun t => k (t+a)) := by
  let f (t : ℝ) := θ t-av θ
  have c := cont h.d
  have cf : Continuous f := by unfold f; fun_prop
  have pf : Function.Periodic f tau := by
    intro t;unfold f;rw [h.p t]
  obtain ⟨a,v,w⟩ := phase pf cf
  refine ⟨a,⟨⟨?_,?_,?_,?_,v⟩,w,?_,?_⟩⟩
  · intro t;dsimp only;rw [add_right_comm,h.p (t+a)]
  · intro t
    apply (((h.d (t+a)).comp t ((hasDerivAt_id' t).add_const a)).sub_const (av θ)).congr_deriv
    ring
  · have r := h.c;fun_prop
  · rw [av_shift pf a]
    unfold f
    rw [av_sub c continuous_const,av_c,sub_self]
  · have p : Function.Periodic (fun t => cos (f t)) tau := pf.comp cos
    rw [av_shift p a]
    unfold f
    simp only [cos_sub]
    rw [av_add (by fun_prop) (by fun_prop),av_ms,av_ms,h.x,h.y]
    ring
  · rw [rms_shift (period_d h.p h.d)];exact cap

theorem rough {z E Q U R X : ℝ}
    (z0 : z ≤ 0) (gap : 4*Q^2 ≤ E-z^2/2) (cap : E ≤ 2.87445)
    (large : 2 ≤ Q^2+z^2/2)
    (bound : R ≤ Q+U) (tail : U ≤ 0.067) (rn0 : 0 ≤ R)
    (split : X = R^2+(z+2.36974)^2/2) : X ≤ 0.56 := by
  have p : -2.4 ≤ z := by
    by_contra! h
    linarith only [sq_nonneg Q,gap,cap,pow_le_pow_left₀
      (show (0:ℝ) ≤ 2.4 by norm_num) (show 2.4 ≤ -z by linarith) 2]
  have q : z ≤ -1.84 := by
    by_contra! h
    linarith only [gap,cap,large,pow_le_pow_left₀ (neg_nonneg.mpr z0)
      (show -z ≤ 1.84 by linarith) 2]
  have a : Q ≤ 0.54 :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq
      (by linarith only [gap,cap,large]) (by norm_num))
  have t : R ≤ 0.607 := by linarith
  linarith only [split,pow_le_pow_left₀ rn0 t 2,
    mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q),q]

variable {θ k : ℝ → ℝ} (z : Aligned θ k)
include z

theorem floor : 2 ≤ rms θ^2 := by
  have c := z.cf
  have p := av_le (f:=fun t => 1-(1/2)*θ t^2)
    (g:=fun t => cos (θ t)) (by fun_prop) (by fun_prop)
    (fun t => by linarith only [one_sub_sq_div_two_le_cos (x:=θ t)])
  rw [av_sub continuous_const (by fun_prop),av_c,av_sm,←rsq,z.close] at p
  linarith

theorem seed : rms (fun t => θ t-ang t)^2 ≤ 0.56 := by
  apply rough z.sign z.secondary z.cap
    (by rw [←z.mass_r];exact floor z) (r_tri (rest_c z.cf) (rest_c ang_c)) model_tail (rn _)
  rw [(z.toAxial.sub model_angle).mass_r,rest_sub z.cf ang_c,firstC_sub z.cf ang_c,model_first]
  ring

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.align
#print axioms BernoulliFlow.Entry.rough
#print axioms BernoulliFlow.Entry.seed
