import Migration.Carrier.Frequency.WeakMatrix

/-! # A complete Fourier matrix eigenbasis with rapid decay obtained from the equation itself -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {U V : ℤ → ℂ} {n m : ℤ}
variable {L : ℝ}

def EigenRow (U V : ℤ → ℂ) (ξ μ : ℝ) (z : ℤ → ℂ) :=
  ∀ n, HasSum (fun l => entry U V ξ n l * z (n-l))
    (((μ - freq ξ n ^ 4 : ℝ) : ℂ) * z n)

theorem matrix_basis (a : RegularMatrix U V) (h : |ξ| ≤ 1) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ CellSpace) (μ : ι → ℝ),
      ∀ i, EigenRow U V ξ (μ i) (coord (b i)) ∧ Fast (coord (b i)) := by
  obtain ⟨q,c,d,s,t⟩ := shifted_inverse a h
  obtain ⟨ι,b,r,e⟩ := compact_basis c s d
  refine ⟨ι,b,fun i => (r i)⁻¹-q.L,fun i => ?_⟩
  have row : EigenRow U V ξ ((r i)⁻¹-q.L) (coord (b i)) := by
    intro n
    rw [← recover (show Inverts U V ξ q.L q.S from t) s (e i).1 (e i).2 n]
    exact a.weak ξ _ _
  have j : MatrixEq U V ξ ((r i)⁻¹-q.L) (coord (b i)) := fun n _ => row n
  have p := j.envelope a.rapid (basis_mass modes _ (b.orthonormal.norm_eq_one i))
  exact ⟨row,fun _ => norm_nonneg _,fun k => (p.column a.rapid h k).1⟩

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.matrix_basis
