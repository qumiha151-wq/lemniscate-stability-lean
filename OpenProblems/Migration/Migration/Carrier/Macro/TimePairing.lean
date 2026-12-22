import Migration.Carrier.Macro.TimeTest

/-! # A bilinear time pairing on continuous paths and its Volterra transpose -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b : ℝ} (l : a ≤ b) (f g : Paths a b)

def test (f : Paths a b) : Paths a b →L[ℂ] ℂ :=
  ((cumulative ⟨b,right_mem_Icc.mpr l⟩).comp (incl a b)).comp
    (ContinuousLinearMap.mul ℂ (Paths a b) f)

theorem test_integral {u v : ℝ → ℂ} (p : ∀ t : Icc a b, f t = u t)
    (q : ∀ t : Icc a b, g t = v t) :
    test l f g = ∫ s in a..b, u s * v s :=
  cumulative_incl (f:=f*g) (g:=fun t => u t*v t)
    (fun t => by rw [ContinuousMap.mul_apply,p,q]) ⟨b,right_mem_Icc.mpr l⟩

theorem test_def :
    test l f g = ∫ s in a..b, liftPath l f s * liftPath l g s :=
  test_integral l f g (fun t => (liftPath_eq l f t).symm)
    (fun t => (liftPath_eq l g t).symm)

theorem test_comm : test l f g = test l g f := by
  simp only [test_def,mul_comm]

theorem test_mul (y : Paths a b) : test l (f*g) y = test l f (g*y) := by
  change cumulative _ (incl a b (f*g*y)) = cumulative _ (incl a b (f*(g*y)))
  rw [mul_assoc]

theorem test_ibp (t : ℝ) :
    (∫ s in a..t, prim l f s * liftPath l g s) =
    prim l f t * prim l g t - ∫ s in a..t, liftPath l f s * prim l g s := by
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (prim_cont l f).continuousOn (prim_cont l g).continuousOn
    (fun x _ => prim_d l f x) (fun x _ => prim_d l g x)
    ((liftPath_cont l f).intervalIntegrable a t) ((liftPath_cont l g).intervalIntegrable a t)
  rwa [show prim l f a = 0 by simp [prim],zero_mul,sub_zero] at e

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.test_def
#print axioms MigrationGeometry.Carrier.Macro.test_ibp
