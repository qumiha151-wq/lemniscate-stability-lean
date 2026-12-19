import BernoulliFlow.FieldTransport

/-! # Normalized curvature evolution in the actual normal motion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

def forcing (t x : ℝ) :=
  -forceN₂ c t x-((κ c t x*forceN c t x-dilation c t)*κ c t x+drift c t x*κ₁ c t x)

theorem κ_joint : Continuous (Function.uncurry (κ c)) := by
  have i := (clipped c c.curvature_continuousOn).comp (continuous_fst.prodMk (point_c c))
  simp only [Function.comp_def,Function.uncurry] at i
  exact ((rad_c c).comp continuous_fst).mul i

theorem κ₁_joint : ContinuousOn (Function.uncurry (κ₁ c)) domain :=
  (((rad_c c).comp continuous_fst).pow 2).continuousOn.mul
    (lifted_field c (P:=curvatureGradient) c.interior.curvatureGradient_joint_smooth.continuousOn)

theorem forceN_joint : ContinuousOn (Function.uncurry (forceN c)) domain :=
  (((rad_c c).comp continuous_fst).pow 3).continuousOn.mul
    (lifted_field c (P:=ActualFlow.force) c.interior.force_joint_smooth.continuousOn)

theorem forceN₂_joint : ContinuousOn (Function.uncurry (forceN₂ c)) domain := by
  let d (f : (ℝ → ℂ) → ℝ → ℝ) (X : ℝ → ℂ) := arcDerivative X (f X)
  have i := c.interior.arcDerivative_joint_smooth (f:=fun t => ActualFlow.force (c.position t))
    c.interior.force_joint_smooth
  have j := c.interior.arcDerivative_joint_smooth (f:=fun t => d ActualFlow.force (c.position t)) i
  exact (((rad_c c).comp continuous_fst).pow 5).continuousOn.mul
    (lifted_field c (P:=d (d ActualFlow.force)) j.continuousOn)

theorem forcing_joint : ContinuousOn (Function.uncurry (forcing c)) domain := by
  have k := (κ_joint c).continuousOn (s:=domain)
  have j := (dilation_c c).comp (continuous_fst (Y:=ℝ))
  exact (forceN₂_joint c).neg.sub ((((k.mul (forceN_joint c)).sub j.continuousOn).mul k).add
    ((drift_c c).continuousOn.mul (κ₁_joint c)))

theorem κ_time (hf : c.IsNormalFEF) (ht : 0<t) (x : ℝ) :
    HasDerivAt (fun u => κ c u x) (clockRate c t*forcing c t x) t := by
  have i := observable_d c (P:=curvature) hf ht x c.interior.curvature_joint_smooth
    (c.interior.intrinsic_bending_rate (c.interior_isNormalFEF hf) (mem_Ioi.mpr ht) _)
  apply ((rad_factor c hf ht).mul i).congr_deriv
  change clockRate c t*dilation c t*rad c t*curvature (X c t) (point c t x)+
    rad c t*(bendingRate (c.position t) (point c t x)+_)=_
  unfold forcing forceN₂ κ κ₁ forceN bendingRate curvatureGradient
  rw [X_eq c ht.le,smul_eq_mul]
  unfold clockRate
  field_simp [(rp c t).ne']
  ring
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.κ_joint
#print axioms BernoulliFlow.Evolution.forcing_joint
#print axioms BernoulliFlow.Evolution.κ_time
