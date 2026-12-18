import SolitonClassification.Minimum.Nash

/-! # Both orientations in physical coordinates -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Turning
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Minimum

theorem flip_rms (f : ℝ → ℝ) : rms (fun t => -f t)^2=rms f^2 := by
  simp only [rsq,neg_sq]

theorem flip_ball {k a : ℝ → ℝ} (h : ball k a) :
    ball (fun t => -k t) (fun t => -a t) := by
  have q : force (fun t => -k t) (fun t => -a t)=fun t => -force k a t := by
    funext t;unfold force;ring
  simpa only [ball,q,flip_rms,neg_mul_neg] using h

theorem reverse {θ k : ℝ → ℝ} (p : Lifted θ k (-1)) :
    Lifted (fun t => -θ t) (fun t => -k t) 1 := by
  refine ⟨fun t => (p.d t).neg,?_,?_,?_⟩
  · intro t;rw [p.inc];ring
  · simp only [cos_neg,p.x]
  · simp only [sin_neg,av_neg,p.y,neg_zero]

theorem both_orientations {θ k v a : ℝ → ℝ} {n : ℝ}
    (hn : n=1 ∨ n= -1) (p : Lifted θ k n) (j : Jet k v a)
    (cap : tau^2*rms k^2 ≤ tau^2+74) (b : ball k a) (s : ℝ) : k s=n := by
  rcases hn with rfl|rfl
  · exact unit_rigidity p j cap b s
  · have q := unit_rigidity (reverse p) j.flip (by rwa [flip_rms]) (flip_ball b) s
    linarith only [q]

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open Physical

theorem lift_integer (C : ClosedUnitFrenetCurve) (n : ℤ)
    (h : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=n*tau) :
    Lifted (turn C) (k C) n := by
  rw [C.positionCurvature_eq] at h
  have i : turn C tau=n*tau := by
    unfold turn k
    rw [intervalIntegral.integral_const_mul,remeasure C C.k,h]
    field_simp [(positive C).ne']
  have p (t : ℝ) : turn C (t+tau)=turn C t+n*tau := by
    have c := (normalized C).ck
    have j := intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=t) (c:=t+tau) (μ:=volume)
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)
    rw [(normalized C).pk.intervalIntegral_add_eq t 0,zero_add] at j
    unfold turn at i ⊢
    rw [←j,i]
  have c := cont (turn_d C)
  refine ⟨turn_d C,p,?_,?_⟩
  · let X (t : ℝ) := Q C t*cos (turn C t)-P C t*sin (turn C t)
    have i : Function.Periodic X tau := by
      intro t;unfold X;rw [qp C t,pp C t,p t,tau,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
    apply av_int i _ (by fun_prop)
    intro t
    apply (((qd C t).mul (turn_d C t).cos).sub ((pd C t).mul (turn_d C t).sin)).congr_deriv
    ring
  · let Y (t : ℝ) := Q C t*sin (turn C t)+P C t*cos (turn C t)
    have i : Function.Periodic Y tau := by
      intro t;unfold Y;rw [qp C t,pp C t,p t,tau,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
    apply av_int i _ (by fun_prop)
    intro t
    apply (((qd C t).mul (turn_d C t).sin).add ((pd C t).mul (turn_d C t).cos)).congr_deriv
    ring

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open Physical

theorem bending_scale (C : ClosedUnitFrenetCurve) :
    tau^2*rms (k C)^2=C.period*bending C := by
  rw [rsq,av,energy,scale];field_simp [tp.ne']

theorem loss_ball {C : ClosedUnitFrenetCurve} (h : loss C ≤ 0) : ball (k C) (a C) := by
  have tp' := tp
  have z : defect (k C) (a C) ≤ 0 := by
    apply le_of_mul_le_mul_right _ (show 0<2*tau^5 by positivity)
    rwa [defect_scale,zero_mul]
  rw [defect,av_def,av_def,←rsq] at z
  exact le_of_mul_le_mul_left (by linarith only [z]) tp

theorem one_turn (C : ClosedUnitFrenetCurve) {n : ℤ} (hn : n=1 ∨ n= -1)
    (h : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=n*tau)
    (cap : C.period*bending C ≤ 4*π^2+74)
    (w : loss C ≤ 0) (s : ℝ) : C.k s=n*tau/C.period := by
  have nc : (n:ℝ)=1 ∨ (n:ℝ)= -1 := by rcases hn with rfl|rfl <;> norm_num
  have j : tau^2*rms (k C)^2 ≤ tau^2+74 := by
    rw [bending_scale,tau];linarith only [cap]
  have e := both_orientations nc (lift_integer C n h) (normalized C) j (loss_ball w)
    (s/scale C)
  rw [k,mul_div_cancel₀ _ (positive C).ne',scale] at e
  have t := C.period_pos
  field_simp [tp.ne'] at e ⊢
  linarith only [e]

end ClosedSimilarity.Minimum

#print axioms ClosedSimilarity.Minimum.flip_ball
#print axioms ClosedSimilarity.Minimum.both_orientations
#print axioms ClosedSimilarity.Minimum.lift_integer
#print axioms ClosedSimilarity.Minimum.loss_ball
#print axioms ClosedSimilarity.Minimum.one_turn
