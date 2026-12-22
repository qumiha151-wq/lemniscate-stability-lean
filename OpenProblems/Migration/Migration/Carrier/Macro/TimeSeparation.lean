import Migration.Carrier.Macro.TimeDensity

/-! # Separation by continuous tests on a nondegenerate time interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b : ℝ} (l : a ≤ b) (f g : Paths a b)

theorem test_norm :
    test l f (star f) = ↑(∫ t in a..b, ‖liftPath l f t‖^2) := by
  rw [test_integral l _ _ (v:=fun t => conj (liftPath l f t))
    (fun t => (liftPath_eq l f t).symm) (fun t => by rw [liftPath_eq]; rfl)]
  have p : Continuous (fun t => ‖liftPath l f t‖^2) := (liftPath_cont l f).norm.pow 2
  have e := Complex.ofRealCLM.intervalIntegral_comp_comm (p.intervalIntegrable (μ:=volume) a b)
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact e

theorem test_zero (h : a < b) (e : ∀ g, test h.le g f = 0) : f = 0 := by
  ext t
  have z := e (star f)
  rw [test_comm,test_norm,Complex.ofReal_eq_zero] at z
  change f t = 0
  by_contra n
  apply (show (0:ℝ) < ∫ s in a..b, ‖liftPath h.le f s‖^2 from ?_).ne' z
  apply intervalIntegral.integral_pos h
    ((liftPath_cont h.le f).norm.pow 2).continuousOn (fun _ _ => sq_nonneg _)
  exact ⟨_,t.property, by rw [Pi.pow_apply,liftPath_eq]; exact pow_pos (norm_pos_iff.mpr n) _⟩

theorem test_ext (h : a < b) (e : ∀ v, test h.le v f = test h.le v g) : f = g := by
  apply sub_eq_zero.mp
  apply test_zero _ h
  intro v
  rw [map_sub,e,sub_self]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.test_ext
