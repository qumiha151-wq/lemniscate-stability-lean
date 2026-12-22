import Migration.Carrier.Frequency.Untwist

/-! # Embed a twisted eigenfunction in circle L² using its periodic representative -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
local instance period_positive : Fact (0 < 2*π) := ⟨by positivity⟩
variable {ξ μ : ℝ} {f g u v : ℝ → ℂ}

abbrev CellSpace := Lp ℂ 2 (@AddCircle.haarAddCircle (2*π) period_positive)
def modes : HilbertBasis ℤ ℂ CellSpace := fourierBasis

def toCell (q : Twisted ξ f) (c : Continuous f) : CellSpace :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
    (circleLift q.demod_cyclic (demod_cont ξ c))

theorem toCell_cf (q : Twisted ξ f) (c : Continuous f) (n : ℤ) :
    cf ξ f n = inner ℂ (modes n) (toCell q c) := by
  rw [← modes.repr_apply_apply,modes,fourierBasis_repr,toCell,
    fourierCoeff_toLp,circle_cf,cf_demod]

theorem toCell_eq (q : Twisted ξ f) (c : Continuous f) (r : Twisted ξ g) (d : Continuous g)
    (h : ∀ n, cf ξ f n = cf ξ g n) : toCell q c = toCell r d := by
  apply modes.repr.injective
  ext n
  simp only [modes.repr_apply_apply,← toCell_cf,h]

def CellEigen.vec (e : CellEigen u v ξ μ f) : CellSpace := toCell e.twist e.cont

theorem CellEigen.coeff (e : CellEigen u v ξ μ f) (n : ℤ) :
    cf ξ f n = inner ℂ (modes n) e.vec := toCell_cf e.twist e.cont n

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.toCell_cf
#print axioms MigrationGeometry.Carrier.Frequency.toCell_eq
#print axioms MigrationGeometry.Carrier.Frequency.CellEigen.coeff
