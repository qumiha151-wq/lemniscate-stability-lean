import SolitonClassification.Reflection.AugmentedField

/-! # Recovering the five means from the already differentiated correctors -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

theorem horizontal (x y : ℝ) : avg (X₁ x y)=γ+(x^2-y^2)/3 := by
  have h := (H₁_d x y).mean
  rwa [map_sub,avg_const,sub_eq_zero] at h

theorem vertical (x y : ℝ) : avg (X₂ x y)=2*x*y/3 := by
  have h := (H₂_d x y).mean
  rwa [map_sub,avg_const,sub_eq_zero] at h

theorem stress (x y : ℝ) : avg (W x y)=2*x/3 := by
  have h := (H₃_d x y).mean
  have f := (fast_d x y).mean
  rw [map_sub,sub_eq_zero] at f
  rwa [map_sub,avg_const,←f,sub_eq_zero] at h

def projection (x y ψ : ℝ) := sin (2*ψ)*drift.re x y+cos (2*ψ)*drift.im x y

theorem signal_avg (x y ψ : ℝ) : avg (signal x y ψ)=projection x y ψ := by
  rw [signal,map_add,map_smul,map_smul,(second_mean _ _).1,(second_mean _ _).2]
  rfl

theorem clock_zero (H : ℝ) {z : State} (p : 0<z.2.1.1) :
    clock ((H,0),z)=(H/z.2.1.1) • (1:Wave) := by
  have i := (region_zero H p).2
  ext t
  rw [clock,ContinuousMap.smul_apply,Family.Pointwise.post_apply recip_cd.continuousOn i]
  simp only [denom,zero_smul,add_zero,constant_apply,ContinuousMap.smul_apply,
    ContinuousMap.one_apply,smul_eq_mul,mul_one,div_eq_mul_inv]

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.stress
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.signal_avg
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.clock_zero
