import SolitonClassification.Minimum.Frequency

/-! # A test that cancels the third moment -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Turning
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Minimum

/-- Dual form of the scale-invariant dissipation inequality.
The test function can be chosen after looking at the curvature. -/
theorem dual_ball {k a w : ℝ → ℝ}
    (ck : Continuous k) (ca : Continuous a) (cw : Continuous w)
    (h : ball k a) :
    (4*av (fun t => w t*force k a t)-rms k^2*av (fun t => w t*k t))^2 ≤
      (rms k^2)^3*rms w^2 := by
  let E := rms k^2
  let G (t : ℝ) := 4*force k a t-E*k t
  have cf : Continuous (force k a) := by unfold force;fun_prop
  have cg : Continuous G := by unfold G;fun_prop
  have m : rms G^2 ≤ E^3 := by
    have e (t : ℝ) : G t^2=16*force k a t^2-8*E*(k t*force k a t)+E^2*k t^2 := by
      unfold G;ring
    rw [rsq,av_eq e,av_add (by fun_prop) (by fun_prop),av_sub (by fun_prop) (by fun_prop),
        av_sm,av_sm,av_sm,←rsq,←rsq]
    unfold E; unfold ball at h
    linarith only [h]
  have y := av_cs cg cw
  rw [←rsq,←rsq] at y
  have f (t : ℝ) : G t*w t=4*(w t*force k a t)-E*(w t*k t) := by unfold G;ring
  rw [av_eq f,av_sub (by fun_prop) (by fun_prop),av_sm,av_sm] at y
  exact y.trans (mul_le_mul_of_nonneg_right m (sq_nonneg _))

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

def variance (k : ℝ → ℝ) := rms (fun t => k t-1)^2
def fourth (k : ℝ → ℝ) := av (fun t => (k t-1)^4)

theorem mean_one {θ k : ℝ → ℝ} (p : Lifted θ k 1) (c : Continuous k) :
    av k=1 := by
  have i := p.turn 0
  rw [zero_add] at i
  rw [av,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => p.d t)
    (c.intervalIntegrable _ _),i]
  field_simp [tp.ne'];ring

theorem test_data {k : ℝ → ℝ} (c : Continuous k) (h : av k=1) :
    rms k^2=1+variance k ∧ rms (fun t => 4-k t)^2=9+variance k ∧
    av (fun t => (4-k t)*k t) = 3-variance k := by
  have i : variance k = rms k^2-1 := by
    rw [variance,r_sub c continuous_const,rsq (fun _ => 1),av_c,av_ms,h];ring
  rw [i]
  refine ⟨by ring,?_,?_⟩
  · rw [r_sub continuous_const c,rsq (fun _ => 4),av_c,av_sm,h];ring
  · have g (t : ℝ) : (4-k t)*k t=4*k t-k t^2 := by ring
    rw [av_eq g,av_sub (by fun_prop) (by fun_prop),av_sm,h,←rsq];ring

theorem test_value {k v a : ℝ → ℝ} (p : Jet k v a) (h : av k=1) :
    av (fun t => (4-k t)*force k a t) =
      rms v^2-1/2*fourth k+3*variance k+3/2 := by
  have b := p.ck
  have c := p.ca
  have j := av_parts p.pk p.pv p.dk p.dv p.cv p.ca
  simp only [←sq,←rsq] at j
  have g (t : ℝ) : (4-k t)*force k a t =
      4*a t-k t*a t+(-1/2)*(k t-1)^4+3*(k t-1)^2+4*(k t-1)+3/2 := by
    unfold force;ring
  rw [av_eq g]
  repeat rw [av_add (by fun_prop) (by fun_prop)]
  rw [av_sub (by fun_prop) (by fun_prop)]
  simp only [av_sm,av_c,av_int p.pv p.dv c,av_sub b continuous_const,h]
  unfold fourth variance
  rw [rsq (fun t => k t-1)]
  linarith only [j]

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

/-- The factor 4 cancels the third moment about the mean. -/
theorem joint {k v a : ℝ → ℝ} (p : Jet k v a) (h : av k=1)
    (u : variance k ≤ 2) (b : ball k a) :
    2*(rms v^2+61/50*variance k) ≤ fourth k := by
  have w := dual_ball p.ck p.ca ((continuous_const (y:=4)).fun_sub p.ck) b
  obtain ⟨y,n,f⟩ := test_data p.ck h
  rw [test_value p h,y,n,f,← mul_one (9:ℝ)] at w
  have m : 0 ≤ variance k := sq_nonneg _
  have i := OneTurnThreshold.scaled_sixty_one (P:=1) zero_le_one m (by simpa using u) w
  linarith only [i]

end ClosedSimilarity.Minimum

#print axioms ClosedSimilarity.Minimum.dual_ball
#print axioms ClosedSimilarity.Minimum.mean_one
#print axioms ClosedSimilarity.Minimum.test_data
#print axioms ClosedSimilarity.Minimum.test_value
#print axioms ClosedSimilarity.Minimum.joint
