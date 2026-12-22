import Migration.Carrier.Frequency.HermitianRows

/-! # Column vectors of the lower-order perturbation have quadratic growth in frequency -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {U V : ℤ → ℂ} {n m : ℤ}

structure RegularMatrix (U V : ℤ → ℂ) : Prop where
  realU : RealCoeff U
  realV : RealCoeff V
  rapid : Rapid (major U V)

theorem regular_of_smooth {u v : ℝ → ℂ} (h : SmoothCell u) (e : SmoothCell v)
    (a : RealCell u) (b : RealCell v) : RegularMatrix (cf 0 u) (cf 0 v) :=
  ⟨a.coeff,b.coeff,major_rapid h.fast e.fast⟩

def colVec (U V : ℤ → ℂ) (ξ : ℝ) (n : ℤ) : CellSpace :=
  ∑' m, lower U V ξ m n • modes m

def mass (U V : ℤ → ℂ) := ∑' l, major U V l

namespace RegularMatrix
variable (a : RegularMatrix U V)
include a

theorem herm (ξ : ℝ) (n m : ℤ) : conj (lower U V ξ n m) = lower U V ξ m n :=
  lower_hermitian a.realU a.realV ξ n m

theorem total : HasSum (major U V) (mass U V) := by
  have s : Summable (major U V) := by simpa using a.rapid.summable 0
  exact s.hasSum

theorem column_bound (ξ : ℝ) (n : ℤ) :
    HasSum (fun m => (1+freq ξ n)^2 * major U V (n-m)) ((1+freq ξ n)^2 * mass U V) ∧
    ∀ m, ‖lower U V ξ m n • modes m‖ ≤ (1+freq ξ n)^2 * major U V (n-m) := by
  refine ⟨((Equiv.subLeft n).hasSum_iff.mpr a.total).mul_left _,fun m => ?_⟩
  rw [norm_smul,modes.orthonormal.norm_eq_one,mul_one,← a.herm ξ n m,RCLike.norm_conj]
  exact entry_bound U V ξ n (n-m)

theorem column_series (ξ : ℝ) (n : ℤ) :
    HasSum (fun m => lower U V ξ m n • modes m) (colVec U V ξ n) := by
  obtain ⟨s,h⟩ := a.column_bound ξ n
  exact (Summable.of_norm_bounded s.summable h).hasSum

theorem column_norm (ξ : ℝ) (n : ℤ) :
    ‖colVec U V ξ n‖ ≤ (1+freq ξ n)^2 * mass U V := by
  obtain ⟨s,h⟩ := a.column_bound ξ n
  exact (a.column_series ξ n).norm_le_of_bounded s h

theorem column_inner (ξ : ℝ) (n m : ℤ) :
    inner ℂ (modes m) (colVec U V ξ n) = lower U V ξ m n :=
  basis_coeff modes (a.column_series ξ n) m

end RegularMatrix

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.RegularMatrix.column_norm
#print axioms MigrationGeometry.Carrier.Frequency.RegularMatrix.column_inner
