import SolitonClassification.Limits.CircuitChart

/-! # Evaluate a continuous test on the two orientations of an actual orbit -/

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

def sign (o : Bool) : ℝ := if o then 1 else -1
@[simp] theorem sign_true : sign true=1 := rfl
@[simp] theorem sign_false : sign false= -1 := rfl
theorem sign_mul (o : Bool) : sign o*sign o=1 := by cases o <;> norm_num
theorem sign_abs (o : Bool) : |sign o|=1 := by cases o <;> norm_num

def θ (o : Bool) (t : ℝ) := sign o*(p.slow.rate*g.time.symm t)

def read (o : Bool) (t : ℝ) : Test →ₐ[ℝ] ℝ where
  toFun F := atPhase (F o t) (θ g o t)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem read_lift (o : Bool) (t : ℝ) (f : Wave) :
    read g o t (lift f)=atPhase f (θ g o t) := rfl

theorem read_c (o : Bool) (F : Test) : Continuous (fun t => read g o t F) := by
  have e : Continuous (θ g o) :=
    continuous_const.mul (continuous_const.mul g.time.symm.continuous)
  exact (F o).continuous.eval ((AddCircle.continuous_mk' cycle).comp e)

theorem read_M (o : Bool) (t : ℝ) : read g o t M₀=p.slow.m t := by
  have h := g.position (g.time.symm t)
  rw [g.time.apply_symm_apply,Motion.phaseAt] at h
  rw [M₀,read_lift,θ,h]
  cases o
  · rw [sign_false,neg_one_mul,←reflect_at,reflect_m,at_m]
  rw [sign_true,one_mul,at_m]

theorem read_V (o : Bool) (t : ℝ) : read g o t V₀=sign o*p.slow.v t := by
  have h := g.velocity (g.time.symm t)
  rw [g.time.apply_symm_apply,Motion.phaseAt] at h
  rw [V₀,read_lift,θ,h]
  cases o
  · rw [sign_false,neg_one_mul,←reflect_at,reflect_v,neg_one_mul,←at_v]
    rfl
  rw [sign_true,one_mul,one_mul,at_v]

theorem read_U (o : Bool) (t : ℝ) : read g o t U=p.slow.cosine t := by
  rw [U,map_pow,show lift mW=M₀ from rfl,map_pow,read_M];rfl

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.read_c
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.read_V
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.read_U
