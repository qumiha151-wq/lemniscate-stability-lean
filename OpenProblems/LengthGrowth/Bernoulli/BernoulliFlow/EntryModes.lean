import BernoulliFlow.EntryEnergy

/-! # Only the first sine survives below frequency three -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

structure Modes (f : ℝ → ℝ) : Prop where
  mean : av f = 0
  cosine : av (fun t => f t*co 1 t) = 0
  two : orth f 2

theorem odd_zero {f : ℝ → ℝ} (p : Function.Periodic f tau) (h : ∀ t,f (-t)= -f t) :
    av f=0 := by
  have a := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=tau) f
  have b := p.intervalIntegral_add_eq (-tau) 0
  rw [neg_add_cancel,zero_add] at b
  simp_rw [h,neg_zero,b,intervalIntegral.integral_neg] at a
  rw [av,neg_eq_self.mp a,zero_div]

theorem anti_zero {f : ℝ → ℝ} (p : Function.Periodic f tau) (h : ∀ t,f (t+π)= -f t) :
    av f=0 := by
  have a := av_shift p π
  simp_rw [h,av_neg] at a
  exact neg_eq_self.mp a

theorem K_modes : Modes K := by
  refine ⟨anti_zero K_p K_anti,odd_zero (K_p.mul (co_p 1)) ?_,?_,?_⟩
  · intro t;rw [K_odd,co_one,co_one,cos_neg,neg_mul]
  · apply anti_zero (K_p.mul (co_p 2))
    intro t;dsimp only [Pi.mul_apply];rw [K_anti]
    unfold co;push_cast
    rw [mul_add,cos_add_two_pi,neg_mul]
  · apply anti_zero (K_p.mul (si_p 2))
    intro t;dsimp only [Pi.mul_apply];rw [K_anti]
    unfold si;push_cast
    rw [mul_add,sin_add_two_pi,neg_mul]

theorem bar_modes : Modes barK := by
  refine ⟨?_,?_,?_,?_⟩ <;> unfold barK <;> av_ring <;> norm_num

theorem Modes.sub {f g : ℝ → ℝ} (a : Modes f) (b : Modes g)
    (cf : Continuous f) (cg : Continuous g) : Modes (fun t => f t-g t) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [av_sub cf cg,a.mean,b.mean,sub_zero]
  · simp only [sub_mul]
    rw [av_sub (by fun_prop) (by fun_prop),a.cosine,b.cosine,sub_zero]
  · simp only [sub_mul]
    rw [av_sub (by fun_prop) (by fun_prop),a.two.1,b.two.1,sub_zero]
  · simp only [sub_mul]
    rw [av_sub (by fun_prop) (by fun_prop),a.two.2,b.two.2,sub_zero]

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.K_modes
#print axioms BernoulliFlow.Entry.bar_modes
#print axioms BernoulliFlow.Entry.Modes.sub
