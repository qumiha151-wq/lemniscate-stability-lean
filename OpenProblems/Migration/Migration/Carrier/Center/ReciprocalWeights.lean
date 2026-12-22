import Migration.Carrier.Center.RelativeWeight

/-! # Invertible polynomial rescaling of slow Fourier coefficients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {x : ℤ → ℤ → E}
variable [NormedSpace ℂ E]

def power (R : ℤ) (k : ℕ) (m : ℤ) := weight R m ^ k

def taper (R : ℤ) (k : ℕ) (m : ℤ) := (power R k m)⁻¹

def scale (a : ℤ → ℝ) (x : ℤ → ℤ → E) (m : ℤ) := (a m : ℂ) • x m

theorem power_pos (R : ℤ) (k : ℕ) (m : ℤ) : 0 < power R k m := pow_pos (weight_pos _ _) _

theorem taper_pos (R : ℤ) (k : ℕ) (m : ℤ) : 0 < taper R k m :=
  inv_pos.mpr (power_pos ..)

theorem pay_cancel (R : ℤ) (k : ℕ) (m : ℤ) : weight R m ^ k * taper R k m = 1 :=
  mul_inv_cancel₀ (power_pos R k m).ne'

theorem restore_input (R : ℤ) (k : ℕ) (x : ℤ → ℤ → E) :
    scale (taper R k) (scale (power R k) x) = x := by
  funext m
  rw [scale,scale,smul_smul,← Complex.ofReal_mul,taper,
    inv_mul_cancel₀ (power_pos ..).ne',Complex.ofReal_one,one_smul]

theorem order_scale (c : ℝ) (p : 0 ≤ c) (s : OrderSum wt j f) :
    OrderSum wt j ((c:ℂ) • f) ∧ orderNorm wt j ((c:ℂ) • f) = c * orderNorm wt j f := by
  have l : HasSum (fun i => wt i^j*‖((c:ℂ) • f) i‖) (c * orderNorm wt j f) := by
    apply (s.hasSum.mul_left c).congr_fun
    intro i
    rw [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg p,mul_left_comm]
  exact ⟨l.summable,l.tsum_eq⟩

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.restore_input
#print axioms MigrationGeometry.Carrier.Center.order_scale
