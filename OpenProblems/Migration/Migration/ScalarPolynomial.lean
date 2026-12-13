import Migration.ScalarTaylor

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


open ExactInitial.Packed
namespace Moments

def denominator : ℤ := 479001600 * 2^360

def weightTerm (m : ℕ → ℤ) (j : ℕ) :=
  (479001600 / (Nat.factorial j:ℤ)) * 2^(30*(12-j)) * m j

def evenPart (m : ℕ → ℤ) :=
  weightTerm m 0 - weightTerm m 2 + weightTerm m 4 -
    weightTerm m 6 + weightTerm m 8 - weightTerm m 10

def oddPart (m : ℕ → ℤ) :=
  weightTerm m 1 - weightTerm m 3 + weightTerm m 5 -
    weightTerm m 7 + weightTerm m 9 - weightTerm m 11

def budget (m : ℕ → ℤ) : Prop :=
  15 * (|evenPart m| + |oddPart m| + m 12) ≤ denominator

instance (m : ℕ → ℤ) : Decidable (budget m) := by unfold budget; infer_instance

def averageTerm (m : ℕ → ℤ) (j : ℕ) : ℂ :=
  (m j : ℂ) / 2^(30*j) * Complex.I^j / (j.factorial:ℂ)

theorem real_average {q : ℝ → ℝ} (cq : Continuous q) :
    meanX (fun x => (q x:ℂ)) = (average q:ℂ) := by
  have a := Complex.ofRealCLM.intervalIntegral_comp_comm (μ:=volume)
    (a:=(0:ℝ)) (b:=period) (cq.intervalIntegrable ..)
  simp only [meanX,average,Complex.ofReal_div,Complex.ofRealCLM_apply] at *
  rw [a]

theorem taylor_average {q : ℝ → ℝ} (cq : Continuous q) (m : ℕ → ℤ)
    (hm : ∀ j ≤ 12, average (fun x => (q x)^j) = (m j:ℝ) / 2^(30*j)) :
    meanX (fun x => taylorDir 12 (q x)) =
      ∑ j ∈ Finset.range 12, averageTerm m j := by
  have int (j : ℕ) : IntervalIntegrable (fun x => ((q x:ℂ)*Complex.I)^j /
      (j.factorial:ℂ)) volume 0 period :=
    ((((Complex.continuous_ofReal.comp cq).mul continuous_const).pow j).div_const _).intervalIntegrable ..
  unfold taylorDir meanX
  rw [intervalIntegral.integral_finsetSum (f:=fun j x => ((q x:ℂ)*Complex.I)^j /
    (j.factorial:ℂ)) (fun j _ => int j),Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have r := real_average (q:=fun x => q x ^ j) (cq.pow j)
  rw [hm j (Finset.mem_range.mp hj).le] at r
  simp only [meanX,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_intCast,
    Complex.ofReal_ofNat] at r
  simp only [averageTerm,mul_pow,intervalIntegral.integral_div,
    intervalIntegral.integral_mul_const]
  rw [← r]
  ring

set_option exponentiation.threshold 1024 in
theorem sum_formula (m : ℕ → ℤ) :
    (∑ j ∈ Finset.range 12, averageTerm m j) =
      ((evenPart m:ℂ) + (oddPart m:ℂ)*Complex.I) / (denominator:ℂ) := by
  norm_num [Finset.sum_range_succ,averageTerm,evenPart,oddPart,denominator,
    weightTerm,Nat.factorial,Complex.I_sq,Complex.I_pow_three,Complex.I_pow_four]
  have red (n : ℕ) : Complex.I^(n+4) = Complex.I^n := by rw [pow_add,Complex.I_pow_four,mul_one]
  rw [red 7,red 6,red 5,red 4,red 3,red 2,red 1]
  simp only [pow_one,Complex.I_sq,Complex.I_pow_three,Complex.I_pow_four]
  ring

end Moments


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.real_average
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.taylor_average
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.sum_formula
