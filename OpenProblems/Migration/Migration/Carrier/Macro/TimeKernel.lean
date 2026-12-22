import Migration.Carrier.Macro.DoublePrimitive

/-! # Evaluate the twice integrated forcing by a continuous operator kernel -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b : ℝ} (l : a ≤ b) (f g : Paths a b)

theorem triangle_integral (t : Icc a b) :
    (∫ s in a..b, liftPath l f s * triangle l g s t) =
    startTest l (startTest l f * g) t := by
  have cf := liftPath_cont l f
  have j : Continuous (fun s => liftPath l f s * triangle l g s t) :=
    cf.mul (((triangle l g).continuous).eval continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals (j.intervalIntegrable a t)
    (j.intervalIntegrable t b)]
  have r : (∫ s in (t:ℝ)..b, liftPath l f s * triangle l g s t) = 0 := by
    rw [← intervalIntegral.integral_zero (E:=ℂ) (a:=(t:ℝ)) (b:=b) (μ:=volume)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.property.2]
    intro s hs
    simp [triangle_apply,min_eq_right hs.1]
  rw [r,add_zero,startTest_apply,prim]
  refine Eq.trans ?_ ((short_triangle l f g t).trans ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.property.1]
    intro s hs
    simp [triangle_apply,min_eq_left hs.2]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le t.property.1]
  intro s hs
  have hs' : s ∈ Icc a b := ⟨hs.1,hs.2.trans t.property.2⟩
  simp [liftPath,projIcc_of_mem l hs',startTest_apply]

theorem double_integral :
    (∫ s in a..b, liftPath l f s • triangle l g s) = startTest l (startTest l f * g) := by
  ext t
  have e := (ContinuousMap.evalCLM ℂ (M:=ℂ) t).intervalIntegral_comp_comm
    ((triangle_cont l f g).intervalIntegrable (μ:=volume) a b)
  exact e.symm.trans (triangle_integral l f g t)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.double_integral
