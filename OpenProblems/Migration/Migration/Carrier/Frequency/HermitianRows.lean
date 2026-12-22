import Migration.Carrier.Frequency.ColumnAction

/-! # Real cell potentials give a Hermitian matrix in every twisted fiber -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {U V : ℤ → ℂ} {n m : ℤ}

def RealCell (f : ℝ → ℂ) := ∀ x, conj (f x) = f x
def RealCoeff (U : ℤ → ℂ) := ∀ l, conj (U l) = U (-l)
def lower (U V : ℤ → ℂ) (ξ : ℝ) (n m : ℤ) := entry U V ξ n (n-m)

theorem avg_conj (f : ℝ → ℂ) : conj (avg f) = avg (fun x => conj (f x)) := by
  simp only [avg,intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),
    map_mul,Complex.conj_ofReal,integral_conj]

theorem RealCell.coeff {f : ℝ → ℂ} (a : RealCell f) : RealCoeff (cf 0 f) := by
  intro l
  rw [cf,cf,avg_conj]
  apply congrArg avg
  funext x
  simp only [map_mul,a x,mode,tone_conj,Int.cast_neg,add_zero,neg_neg]

theorem lower_eq (U V : ℤ → ℂ) (ξ : ℝ) (n m : ℤ) :
    lower U V ξ n m = U (n-m) - symbol ξ n * symbol ξ m * V (n-m) := by
  rw [lower,entry,sub_sub_cancel]

theorem lower_hermitian (a : RealCoeff U) (b : RealCoeff V) (ξ : ℝ) (n m : ℤ) :
    conj (lower U V ξ n m) = lower U V ξ m n := by
  simp only [lower_eq,map_sub,map_mul,symbol,Complex.conj_ofReal,a (n-m),b (n-m),neg_sub]
  ring

theorem jacU_real : RealCell jacU := fun _ => Complex.conj_ofReal _
theorem jacV_real : RealCell jacV := fun _ => Complex.conj_ofReal _

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.RealCell.coeff
#print axioms MigrationGeometry.Carrier.Frequency.lower_hermitian
