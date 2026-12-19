import SolitonClassification.Limits.PhaseTests

/-! # Algebra of observations independent of fast phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

def Plain (f : Test) := ∀ b t, ∃ c : ℝ, f b t=c • (1:Wave)

theorem plain_one : Plain 1 := fun _ _ => ⟨1,by rw [one_smul];rfl⟩
theorem plain_zero : Plain 0 := fun _ _ => ⟨0,by rw [zero_smul];rfl⟩

namespace Plain
variable {f g : Test}

theorem mul (a : Plain f) (k : Plain g) : Plain (f*g) := by
  intro b t
  obtain ⟨x,h⟩ := a b t
  obtain ⟨y,i⟩ := k b t
  exact ⟨x*y,by rw [Pi.mul_apply,ContinuousMap.mul_apply,h,i,smul_mul_assoc,one_mul,smul_smul]⟩

theorem add (a : Plain f) (k : Plain g) : Plain (f+g) := by
  intro b t
  obtain ⟨x,h⟩ := a b t
  obtain ⟨y,i⟩ := k b t
  exact ⟨x+y,by rw [Pi.add_apply,ContinuousMap.add_apply,h,i,add_smul]⟩

theorem smul (a : Plain f) (r : ℝ) : Plain (r • f) := by
  intro b t
  obtain ⟨x,h⟩ := a b t
  exact ⟨r*x,by rw [Pi.smul_apply,ContinuousMap.smul_apply,h,smul_smul]⟩

theorem power (a : Plain f) (n : ℕ) : Plain (f^n) := by
  induction n with
  | zero => rw [pow_zero];exact plain_one
  | succ n ih => rw [pow_succ];exact ih.mul a

theorem pull (a : Plain f) (g : Test) : frozen (f*g)=f*frozen g := by
  funext b
  apply ContinuousMap.ext
  intro t
  obtain ⟨x,h⟩ := a b t
  rw [projected,Pi.mul_apply,ContinuousMap.mul_apply,h,smul_mul_assoc,one_mul,map_smul,
    Pi.mul_apply,ContinuousMap.mul_apply,h,projected,smul_mul_assoc,one_mul,smul_smul,smul_eq_mul]

end Plain

theorem frozen_lift (c : Wave) : frozen (lift c)=avg c • (1:Test) := rfl

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Plain.pull
#print axioms ClosedSimilarity.Limits.Exponential.frozen_lift
