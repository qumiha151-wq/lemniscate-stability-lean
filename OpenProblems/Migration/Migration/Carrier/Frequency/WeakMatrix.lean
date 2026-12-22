import Migration.Carrier.Frequency.CompactBasis

/-! # Recover the exact infinite matrix equation from a resolvent eigenvector -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {U V : ℤ → ℂ} {n m : ℤ}
variable {L : ℝ}

def coord (x : CellSpace) (n : ℤ) := inner ℂ (modes n) x

theorem RegularMatrix.weak (a : RegularMatrix U V) (ξ : ℝ) (x : CellSpace) (n : ℤ) :
    HasSum (fun l => entry U V ξ n l * coord x (n-l)) (inner ℂ (colVec U V ξ n) x) := by
  apply ((Equiv.subLeft n).hasSum_iff.mpr
    (modes.hasSum_inner_mul_inner (colVec U V ξ n) x)).congr_fun
  intro l
  simp only [Function.comp_apply,Equiv.subLeft_apply,coord]
  rw [← inner_conj_symm (colVec U V ξ n),a.column_inner,a.herm,lower,sub_sub_cancel]

def Inverts (U V : ℤ → ℂ) (ξ L : ℝ) (S : CellSpace →L[ℂ] CellSpace) :=
  ∀ n, S (((L + freq ξ n ^ 4:ℝ):ℂ) • modes n + colVec U V ξ n) = modes n

theorem recover {S : CellSpace →L[ℂ] CellSpace} (d : Inverts U V ξ L S)
    (a : S.toLinearMap.IsSymmetric) {x : CellSpace} {r : ℝ} (p : r ≠ 0)
    (t : S x = (r : ℂ) • x) (n : ℤ) :
    inner ℂ (colVec U V ξ n) x = (((r⁻¹-L)-freq ξ n ^ 4:ℝ):ℂ) * coord x n := by
  have j := a (((L + freq ξ n ^ 4:ℝ):ℂ) • modes n + colVec U V ξ n) x
  simp only [ContinuousLinearMap.coe_coe,d n,t,inner_smul_right,inner_add_left,
    inner_smul_left,Complex.conj_ofReal] at j
  have z : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p
  unfold coord
  apply mul_left_cancel₀ z
  push_cast at j ⊢
  field_simp
  linear_combination -j

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.RegularMatrix.weak
#print axioms MigrationGeometry.Carrier.Frequency.recover
