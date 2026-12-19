import SolitonClassification.Limits.PhaseTrajectory

/-! # A repeat of the three phase variables gives an arclength translation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

variable {p : Profile} {a : p.slow.Chart} {k : ℕ}

theorem translate_wave (z : Motion) (k : ℕ) (x : ℝ) :
    z.phaseAt (x+k*z.step)=z.phaseAt x+k*cycle := by
  rw [Motion.phaseAt,Motion.phaseAt,Motion.step]
  have i := z.rate_pos
  field_simp;ring

theorem phase_repeat (h : Function.Periodic (path p a) (k*p.slow.step)) (x : ℝ) :
    let s := a.time x
    let t := a.time (x+k*p.slow.step)
    p.slow.m t=p.slow.m s ∧ p.slow.v t=p.slow.v s ∧
    p.slow.w t=p.slow.w s ∧ p.along t=p.along s ∧ p.across t=p.across s := by
  simp only [a.position,a.velocity,translate_wave,(M_p.nat_mul k) _,(V_p.nat_mul k) _,
    true_and]
  exact ⟨congrArg W (h x),congrArg X (h x),congrArg Y (h x)⟩

theorem phase_time_period (h : Function.Periodic (path p a) (k*p.slow.step)) :
    ∀ x, a.time (x+k*p.slow.step)=a.time x+(a.time (k*p.slow.step)-a.time 0) := by
  let l := k*p.slow.step
  let f x := a.time (x+l)-a.time x
  have v (x : ℝ) : p.slow.speed (a.time (x+l))=p.slow.speed (a.time x) := by
    rw [←speed_eq (p:=p) (a.live _),←speed_eq (p:=p) (a.live _)]
    obtain ⟨m,n,_⟩ := phase_repeat h x
    rw [show x+l=x+k*p.slow.step from rfl,m,n]
    exact congrArg (speed _ _ _) (h x)
  have d (x : ℝ) : HasDerivAt f 0 x := by
    apply (((a.time_d _).comp x ((hasDerivAt_id' x).add_const l)).sub
      (a.time_d _)).congr_deriv
    rw [v,mul_one,sub_self]
  intro x
  have i := is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
    (fun y => (d y).deriv) x 0
  rw [←sub_eq_iff_eq_add']
  simpa only [f,l,zero_add] using i

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.phase_time_period
