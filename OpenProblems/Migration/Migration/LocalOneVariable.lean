import Migration.LocalWords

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


namespace LocalRate


/-- Collect the powers of y after setting the spatial argument to zero. -/
def degree : Series → ℕ
  | [] => 0
  | z :: p => max z.1 (degree p)

def atPower (p : Series) (j : ℕ) : ℝ :=
  (p.map fun z => if j = z.1 then z.2.2.re else 0).sum

theorem as_power (p : Series) {n : ℕ} (h : degree p ≤ n) (y : ℝ) :
    (val p y 0).re = powerSum (atPower p) n y := by
  induction p with
  | nil => simp [val_nil,powerSum,atPower]
  | cons z p ih =>
    rw [degree,max_le_iff] at h
    rw [val_cons,Complex.add_re,ih h.2]
    have unit : direction ((z.2.1:ℝ)*0) = 1 := by simp [direction]
    rw [unit,mul_one,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    have e (j : ℕ) : atPower (z::p) j =
        (if j=z.1 then z.2.2.re else 0) + atPower p j := by simp [atPower]
    have a : z.1 ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le h.1)
    simp only [powerSum,e,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
    simp [a]

def supAbs (p : Series) := chebNorm (atPower p) (degree p)
def supOne (p : Series) := chebUpper (atPower p) (degree p)

theorem all_y (p : Series) {y : ℝ} (hy : |y| ≤ 1) :
    |(val p y 0).re| ≤ supAbs p ∧ (val p y 0).re ≤ supOne p := by
  rw [as_power p le_rfl y]
  exact powerSum_bound _ _ hy

def diffS (p q : Series) : Series := p ++ times q (-1)

theorem val_diffS (p q : Series) (y x : ℝ) :
    val (diffS p q) y x = val p y x - val q y x := by
  rw [diffS,val_append,val_times,neg_one_mul,sub_eq_add_neg]

def imagS (p : Series) : Series := times p (-Complex.I)

theorem val_imagS (p : Series) (y x : ℝ) : (val (imagS p) y x).re = (val p y x).im := by
  simp [imagS,val_times,Complex.mul_re]

end LocalRate


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.as_power
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.all_y
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_diffS
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_imagS
