import Migration.Carrier.Macro.VanishingColumns

/-! # Fourier coefficients of a smooth fixed-period multiplier as time paths -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

structure Factor where
  fn : ℝ × ℝ → ℂ
  reg : SmoothFamily fn

namespace Factor
variable (F : Factor)

def atTime : ℝ → ℝ → ℂ := slice F.fn

def dx : Factor := ⟨spaceD F.fn,F.reg.next⟩

def coef (a b : ℝ) (n : ℤ) : Paths a b :=
  ⟨fun t => cf 0 (F.atTime t) n,
    (cf_continuous F.reg.smooth.continuous n).comp continuous_subtype_val⟩

theorem coef_apply (t : Icc a b) (n : ℤ) :
    F.coef a b n t = cf 0 (F.atTime t) n := rfl

theorem deriv (t x : ℝ) : HasDerivAt (F.atTime t) (F.dx.atTime t x) x :=
  F.reg.space t x

theorem cell (t : ℝ) : SmoothCell (F.atTime t) :=
  ⟨F.reg.cyc t,F.reg.smooth_slice t⟩

theorem bound (a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x, ‖F.atTime t x‖ ≤ K :=
  spatial_bound F.reg.smooth.continuous F.reg.period a b

theorem moment (a b : ℝ) (k : ℕ) : Majorant k (fun n => ‖F.coef a b n‖) := by
  obtain ⟨C,v,q⟩ := F.reg.majorant (D:=Icc a b) isCompact_Icc k
  refine ⟨fun _ => norm_nonneg _,(kernel_sum.mul_left C).of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (wt_pos _).le _) (norm_nonneg _)) ?_⟩
  exact fun n => path_weight (pow_nonneg (wt_pos n).le _) (mul_nonneg v.le (kernel_nn n))
    (fun t => q _ t.property n)

end Factor

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Factor.moment
#print axioms MigrationGeometry.Carrier.Macro.Factor.deriv
