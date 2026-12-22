import Migration.Carrier.Macro.AdjointSymbol

/-! # Identify a Fourier column of each transposed block -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

variable {w : Slot → Paths a b} {e : Bool} {t : Icc a b}

def Reads (f : Field a b) (w : Slot → Paths a b) (e : Bool) (t : Icc a b) :=
  ∀ m : ℤ, cf 0 (f.u t) (-m) = w (e,m) t

variable {f : Field a b}

theorem Reads.mul (p : Reads f w e t) (F : Factor) (n : ℤ) :
    HasSum (fun m => F.coef a b (m - -n) t * w (e,m) t)
      (cf 0 (mul0 F f t) n) := by
  have r : Continuous (f.u t) := f.cu.comp (continuous_const.prodMk continuous_id)
  apply ((Equiv.subRight (-n)).hasSum_iff.mpr ((F.cell t).product r 0 n)).congr_fun
  intro m
  rw [Function.comp_apply,Equiv.subRight_apply,show n-(m - -n) = -m by omega,p m]
  rfl

theorem Reads.block (p : Reads f w e t) (D : Law a b d) (j : Bool) (n : ℤ) :
    HasSum (fun m => (D.matrix (e,m) (j,-n) * w (e,m)) t)
      (cf 0 (Macro.block (D.leading e j) (D.B e j) (D.C e j) f t) n) := by
  rw [block_cf]
  apply ((((p.mul (D.leading e j) n).mul_left _).add
    ((p.mul (D.B e j) n).mul_left _)).add (p.mul (D.C e j) n)).congr_fun
  intro m
  simp only [Law.matrix,ContinuousMap.mul_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,add_mul,mul_assoc]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Reads.block
