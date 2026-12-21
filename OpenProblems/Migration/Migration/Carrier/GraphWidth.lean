import Migration.Carrier.GraphTangent

/-! # The jump is the actual first derivative of angular width -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

def angularSlope (t s : ℝ) := V.u s / V.along t s *
    dslope arctan 0 (V.across t s / V.along t s)

@[simp] theorem slope_zero : V.angularSlope 0 = V.u := by
  funext s
  simp [angularSlope,dslope_same,(hasDerivAt_arctan 0).deriv]

theorem angularSlope_cont (s : ℝ) :
    ContinuousAt (Function.uncurry V.angularSlope) (0,s) := by
  have h : Function.uncurry V.along (0,s) ≠ 0 := by simp [Function.uncurry]
  have c : Continuous (Function.uncurry V.across) :=
    continuous_fst.mul (V.cu.comp continuous_snd)
  have a : ContinuousAt (dslope arctan 0) (Function.uncurry V.across (0,s) /
      Function.uncurry V.along (0,s)) := by
    simp only [Function.uncurry,across_zero,zero_div]
    exact continuousAt_dslope_same.mpr (hasDerivAt_arctan 0).differentiableAt
  exact (((V.cu.comp continuous_snd).continuousAt).div V.along_cont.continuousAt h).mul
    (a.comp (f := Function.uncurry V.across / Function.uncurry V.along)
      (x := (0,s)) (c.continuousAt.div V.along_cont.continuousAt h))

theorem angularSlope_eq (t s : ℝ) :
    V.angle t s = heading s + t * V.angularSlope t s := by
  unfold angle angularSlope
  rw [← mul_assoc,← mul_div_assoc,← show V.across t s = t*V.u s from rfl]
  generalize V.across t s / V.along t s = a
  by_cases h : a = 0
  · simp [h]
  rw [dslope_of_ne _ h,slope_def_field,arctan_zero,sub_zero,sub_zero,mul_div_cancel₀ _ h]

theorem width_d (h : Function.Periodic V.v (2*π)) :
    HasDerivAt (fun t => width (V.angle t)) V.jump 0 := by
  have p : Function.Periodic (V.angularSlope 0) (2*π) := by
    rw [slope_zero]; exact periodic_d V.dv h
  have v := width_derivative V.angularSlope_cont V.angularSlope_eq p
  rw [slope_zero] at v
  exact v

theorem lower_width (h : Function.Periodic V.v (2*π)) (n : V.jump < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), width (V.angle t) < π := by
  have e := eventually_decreases (V.width_d h) n
  rw [angle_zero,width_wave] at e
  exact e

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.width_d
#print axioms MigrationGeometry.Carrier.Jet.lower_width
