import SolitonClassification.Limits.ObservableLaw

/-! # All weighted observables return after the given support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Orbit
variable {p : Circuit} (g : p.slow.Chart)

theorem phase_period (o : Bool) (f : Wave) {u : ℝ} (a : p.SupportLap u) :
    Function.Periodic (fun t => atPhase f (θ g o t)) u := by
  obtain ⟨k,_,h⟩ := p.cycle_number a g
  intro t
  have e : p.slow.rate*(k*p.slow.step)=k*cycle := by
    rw [Motion.step,mul_left_comm,mul_div_cancel₀ _ p.slow.rate_pos.ne']
  have i := (at_p f).nat_mul k
  dsimp only [θ]
  rw [h,mul_add,e,mul_add]
  cases o
  · simp only [sign_false,neg_one_mul]
    exact i.neg _
  simp only [sign_true,one_mul]
  exact i _

theorem observable_period (o : Bool) (n i j k : ℕ) (f : Wave)
    {u : ℝ} (a : p.SupportLap u) :
    Function.Periodic (observable g o n i j k f) u := by
  intro t
  simp only [observable,read_atom,energy,weight,density,X,Y,s,p.along_period a t,
    p.across_period a t,p.w_period a t]
  rw [show atPhase f (θ g o (t+u))=atPhase f (θ g o t) from phase_period g o f a t]

theorem reversed (j k : ℕ) (t : ℝ) :
    read g true t ((frame g).atom 0 j k 1)=read g false t ((frame g).atom 0 j k 1) := by
  have e : energy p true t=energy p false t := by
    simp only [energy,X,sign_true,sign_false,one_mul,neg_one_mul,neg_div,neg_sq]
  simp only [read_atom,pow_zero,e]
  rfl

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.phase_period
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.observable_period
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.reversed
