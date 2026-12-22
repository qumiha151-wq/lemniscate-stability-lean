import Migration.Carrier.Frequency.CellTone

/-! # Normalized Floquet coefficients and their uniform bound on one period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}

def avg (f : ℝ → ℂ) := ((1 / (2*π) : ℝ):ℂ) * ∫ x in (0:ℝ)..2*π, f x
def cf (ξ : ℝ) (f : ℝ → ℂ) (n : ℤ) := avg (fun x => conj (mode ξ n x)*f x)
def Cyclic (f : ℝ → ℂ) := Function.Periodic f (2*π)
def Twisted (ξ : ℝ) (f : ℝ → ℂ) := ∀ x, f (x+2*π) = phase ξ * f x

theorem cyclic_zero : Twisted 0 f ↔ Cyclic f := by
  simp only [Twisted,Cyclic,Function.Periodic,phase,tone_zero,one_mul]

theorem avg_const_mul (c : ℂ) (f : ℝ → ℂ) : avg (fun x => c*f x) = c*avg f := by
  rw [avg,intervalIntegral.integral_const_mul,avg,mul_left_comm]

theorem avg_add (a : Continuous f) (b : Continuous g) :
    avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg,intervalIntegral.integral_add (a.intervalIntegrable ..) (b.intervalIntegrable ..),
    mul_add]
  rfl

theorem cf_const_mul (ξ : ℝ) (f : ℝ → ℂ) (c : ℂ) (n : ℤ) :
    cf ξ (fun x => c*f x) n = c * cf ξ f n := by
  rw [cf,cf,← avg_const_mul]
  exact congrArg avg (funext fun x => mul_left_comm ..)

theorem test_cont (ξ : ℝ) (n : ℤ) (a : Continuous f) :
    Continuous (fun x => conj (mode ξ n x)*f x) := (mode_cont ξ n).star.mul a

theorem cf_add (ξ : ℝ) (n : ℤ) (a : Continuous f) (b : Continuous g) :
    cf ξ (fun x => f x+g x) n = cf ξ f n + cf ξ g n := by
  simp only [cf,mul_add]
  exact avg_add (test_cont _ _ a) (test_cont _ _ b)

theorem avg_bound {C : ℝ} (h : ∀ x ∈ Icc (0:ℝ) (2*π), ‖f x‖ ≤ C) : ‖avg f‖ ≤ C := by
  have p : 0 < 2*π := by positivity
  have z := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2*π) (f := f) (C := C) (fun x hx => h x (by
      rw [uIoc_of_le p.le] at hx
      exact Ioc_subset_Icc_self hx))
  rw [avg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left z (by positivity)).trans
  rw [sub_zero,abs_of_pos p]
  exact le_of_eq (by field_simp)

theorem cf_bound {C : ℝ} (h : ∀ x ∈ Icc (0:ℝ) (2*π), ‖f x‖ ≤ C)
    (ξ : ℝ) (n : ℤ) : ‖cf ξ f n‖ ≤ C := by
  apply avg_bound
  intro x hx
  rw [norm_mul,RCLike.norm_conj,mode_norm,one_mul]
  exact h x hx

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.avg_bound
#print axioms MigrationGeometry.Carrier.Frequency.cf_bound
#print axioms MigrationGeometry.Carrier.Frequency.cf_add
