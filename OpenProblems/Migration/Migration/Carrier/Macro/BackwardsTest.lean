import Migration.Carrier.Macro.TimePairing

/-! # The terminal primitive is the transpose, with the other endpoint detected by constants -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b : ℝ} (l : a ≤ b) (f g : Paths a b)

def endTest : Paths a b := ⟨fun t => prim l f b-prim l f t,
  continuous_const.sub ((prim_cont l f).comp continuous_subtype_val)⟩

theorem endTest_apply (t : Icc a b) : endTest l f t = prim l f b - prim l f t := rfl

theorem transpose : test l (startTest l f) g = test l f (endTest l g) := by
  have c := liftPath_cont l f
  rw [test_integral l _ _ (startTest_apply l f) (fun t => (liftPath_eq l g t).symm),
    test_integral l _ _ (v:=fun t => prim l g b - prim l g t) (fun t => (liftPath_eq l f t).symm) (endTest_apply l g),test_ibp]
  simp_rw [mul_sub]
  have j : Continuous (fun s => liftPath l f s * prim l g b) := c.mul continuous_const
  have k : Continuous (fun s => liftPath l f s * prim l g s) := c.mul (prim_cont l g)
  rw [intervalIntegral.integral_sub (j.intervalIntegrable ..) (k.intervalIntegrable ..),
    intervalIntegral.integral_mul_const]
  rfl

theorem test_one : test l 1 f = prim l f b := by
  rw [test_integral l _ _ (u:=fun _ => 1) (fun _ => rfl)
    (fun t => (liftPath_eq l f t).symm)]
  simp [prim]

theorem endTest_evolves : Evolves (endTest l f) (incl a b (-f)) := by
  intro t s
  rw [endTest_apply,endTest_apply,map_neg,map_neg,map_neg,sub_sub_sub_cancel_left]
  exact (startTest_evolves l f s t).trans (by abel)

theorem endTest_left (h : test l 1 f = 0) :
    endTest l f ⟨a,left_mem_Icc.mpr l⟩ = 0 := by
  rw [test_one] at h
  rw [endTest_apply,h]
  simp [prim]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.transpose
#print axioms MigrationGeometry.Carrier.Macro.endTest_evolves
