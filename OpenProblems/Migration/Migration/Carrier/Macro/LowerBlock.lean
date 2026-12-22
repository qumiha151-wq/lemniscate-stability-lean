import Migration.Carrier.Macro.TransposedColumns

/-! # Remove the principal second derivative and estimate the lower-order block -/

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

def lower0 (F G H : Factor) (t x : ℝ) : ℂ :=
  F.dx.dx.atTime t x - G.dx.atTime t x + H.atTime t x
def lower1 (F G : Factor) (t x : ℝ) : ℂ :=
  2*F.dx.atTime t x - G.atTime t x

def rest (x : ℝ) := lower0 F G H t x * f.u t x + lower1 F G t x * f.x t x

theorem block_eq (x : ℝ) :
    block F G H f t x = F.atTime t x * f.xx t x + rest F G H f t x := by
  unfold block mul0 mul1 mul2 rest lower0 lower1
  ring

theorem lower0_bound (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x, ‖lower0 F G H t x‖ ≤ M := by
  apply spatial_bound (f:=Function.uncurry (lower0 F G H))
  · exact ((F.dx.dx.reg.smooth.continuous.sub G.dx.reg.smooth.continuous).add
      H.reg.smooth.continuous)
  intro s x
  simp only [Function.uncurry_apply_pair,lower0,(F.dx.dx.cell s).cyc x,
    (G.dx.cell s).cyc x,(H.cell s).cyc x]

theorem lower1_bound (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x, ‖lower1 F G t x‖ ≤ M := by
  apply spatial_bound (f:=Function.uncurry (lower1 F G))
  · exact ((continuous_const.mul F.dx.reg.smooth.continuous).sub G.reg.smooth.continuous)
  intro s x
  simp only [Function.uncurry_apply_pair,lower1,(F.dx.cell s).cyc x,(G.cell s).cyc x]

theorem rest_bound (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : Field a b) t, t ∈ Icc a b → ∀ x,
      ‖rest F G H f t x‖ ≤ M*(‖f.u t x‖+‖f.x t x‖) := by
  obtain ⟨C,p,y⟩ := lower0_bound F G H a b
  obtain ⟨D,q,z⟩ := lower1_bound F G a b
  refine ⟨C+D,add_nonneg p q,fun f t h x => ?_⟩
  rw [rest,mul_add]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((y t h x).trans (le_add_of_nonneg_right q)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ((z t h x).trans (le_add_of_nonneg_left p)) (norm_nonneg _))

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.block_eq
#print axioms MigrationGeometry.Carrier.Macro.rest_bound
