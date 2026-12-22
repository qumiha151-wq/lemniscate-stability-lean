import Migration.Carrier.Macro.SystemOrder

/-! # First and second spatial derivatives of products with adjoint components -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

variable (F G H : Factor) (f : Field a b) (t : ℝ)

def mul0 (x : ℝ) := F.atTime t x * f.u t x
def mul1 (x : ℝ) := F.dx.atTime t x * f.u t x + F.atTime t x * f.x t x
def mul2 (x : ℝ) := F.dx.dx.atTime t x * f.u t x +
  2*F.dx.atTime t x * f.x t x + F.atTime t x * f.xx t x

theorem mul0_d (x : ℝ) : HasDerivAt (mul0 F f t) (mul1 F f t x) x :=
  (F.deriv t x).mul (f.xu t x)

theorem mul1_d (x : ℝ) : HasDerivAt (mul1 F f t) (mul2 F f t x) x := by
  apply (((F.dx.deriv t x).mul (f.xu t x)).add
    ((F.deriv t x).mul (f.x2 t x))).congr_deriv
  unfold mul2
  ring

theorem mul0_cont : Continuous (mul0 F f t) :=
  continuous_iff_continuousAt.mpr fun x => (mul0_d F f t x).continuousAt

theorem mul1_cont : Continuous (mul1 F f t) :=
  continuous_iff_continuousAt.mpr fun x => (mul1_d F f t x).continuousAt

theorem mul2_cont : Continuous (mul2 F f t) := by
  have p : Continuous (f.u t) := f.cu.comp (continuous_const.prodMk continuous_id)
  have q : Continuous (f.x t) := f.cx.comp (continuous_const.prodMk continuous_id)
  have r : Continuous (f.xx t) := f.cxx.comp (continuous_const.prodMk continuous_id)
  exact ((((F.dx.dx.cell t).smooth.continuous.mul p)).add
    ((continuous_const.mul (F.dx.cell t).smooth.continuous).mul q)).add
    ((F.cell t).smooth.continuous.mul r)

theorem mul0_twist : Twisted 0 (mul0 F f t) := by
  apply cyclic_zero.mpr
  intro x
  unfold mul0
  rw [(F.cell t).cyc x,f.pu t x]

theorem mul1_twist : Twisted 0 (mul1 F f t) := (mul0_twist F f t).derivative (mul0_d F f t)

theorem mul2_twist : Twisted 0 (mul2 F f t) := (mul1_twist F f t).derivative (mul1_d F f t)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.mul2_cont
#print axioms MigrationGeometry.Carrier.Macro.mul2_twist
