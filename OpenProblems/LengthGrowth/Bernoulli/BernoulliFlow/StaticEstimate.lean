import BernoulliFlow.IntoTube

/-! # The coercive force inequality in the original arclength coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

namespace Tube
variable (a : Tube)

def weight (t : ℝ) := a.P t+a.h t^2/2-rms a.h^2/2
@[fun_prop] theorem weight_c : Continuous a.weight := by unfold weight;fun_prop
theorem weight_p : Function.Periodic a.weight tau := by
  intro t;unfold weight;rw [a.Pp,a.jet.pk]

theorem weight_d (t : ℝ) : HasDerivAt a.weight (a.k t*a.y t) t := by
  apply (((a.Pd t).add (((a.jet.dk t).pow 2).div_const 2)).sub_const _).congr_deriv
  unfold k;push_cast;ring

theorem weight_m : av a.weight=0 := by
  have q (t : ℝ) : a.weight t=a.P t+(1/2)*a.h t^2-rms a.h^2/2 := by unfold weight;ring
  rw [av_eq q,av_sub (by fun_prop) continuous_const,av_add (by fun_prop) (by fun_prop),
    a.Pm,av_sm,←rsq,av_c];ring
end Tube

/-- The auxiliary function is constructed in the proof. Both curvature and its first
two derivatives stay in the original arclength coordinate. -/
theorem static_estimate {θ k v f : ℝ → ℝ} (a : ClosedAngle θ k) (j : Jet k v f)
    {s : ℝ} (m : loss k s=gap k) (b : gap k ≤ 0.32504^2) :
    ∃ w : ℝ → ℝ, Function.Periodic w tau ∧ av w=0 ∧
    (∀ t, HasDerivAt w (k t*(v t-D (t-s))) t) ∧
    0.029*gap k ≤ av (fun t =>
      (f t+2/9*K (t-s)^3+k t*w t)*(f t+k t^3/2)) := by
  let u := into a j m b
  have i (t : ℝ) : u.k (t-s)=k t := by unfold u;rw [into_k,sub_add_cancel]
  have ii (t : ℝ) : u.F (t-s)=f t+k t^3/2 := by unfold u;rw [into_F,sub_add_cancel]
  have p : Function.Periodic (fun t => u.A t*u.F t) tau := by
    intro t
    have k0 : Function.Periodic u.k tau := K_p.add u.jet.pk
    have g0 : Function.Periodic u.g tau := period_d u.jet.pv u.jet.dv
    dsimp only [Tube.A,Tube.F]
    rw [g0,k0,u.Pp,u.jet.pk,K_p]
  refine ⟨fun t => u.weight (t-s),?_,?_,?_,?_⟩
  · intro t;dsimp only;rw [add_sub_right_comm,u.weight_p]
  · simp only [sub_eq_add_neg];rw [av_shift u.weight_p,u.weight_m]
  · intro t
    have h := translate_deriv u.weight_d (-s) t
    rw [←sub_eq_add_neg,i] at h
    have e : u.y (t-s)=v t-D (t-s) := by dsimp only [u,into];rw [sub_add_cancel]
    rw [e] at h
    exact h
  have q := u.estimate
  rw [show rms u.h^2=gap k from m,←av_shift p (-s)] at q
  convert q using 1
  apply av_eq
  intro t
  rw [←sub_eq_add_neg,ii,Tube.A,i]
  have e : u.g (t-s)=f t+2/9*K (t-s)^3 := by dsimp only [u,into];rw [sub_add_cancel];ring
  rw [e];rfl

theorem enter {θ k : ℝ → ℝ} (a : ClosedAngle θ k)
    (cap : tau^2*rms k^2 ≤ 4*π^2+74) : gap k < 0.299^2 := by
  obtain ⟨s,_,b⟩ := angular a cap
  exact (gap_le (period_d a.p a.d) s).trans_lt ((sq_lt_sq₀ (rn _) (by norm_num)).mpr b)
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.static_estimate
#print axioms BernoulliFlow.Contraction.enter
