import Migration.Carrier.NormalComponentsSmooth

/-! # Transfer the normal variation to a real linear periodic matrix -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical

def matrix (x : ℝ) := fderiv ℝ (components x) 0

theorem components_smul (x s : ℝ) (q : RealJet) :
    components x (s • q) = s • components x q := by
  simp only [components,pair,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,
    Prod.mk.injEq]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩ <;> ring

theorem matrix_apply (x : ℝ) (q : RealJet) : matrix x q = components x q :=
  section_linear (f := components) (p := x) (components_smooth _) (components_smul x) q

theorem matrix_smooth : ContDiff ℝ ∞ matrix :=
  contDiff_iff_contDiffAt.mpr fun _ => differential_smooth (components_smooth _)

theorem matrix_period : Function.Periodic matrix (2*π) := by
  intro x
  apply ContinuousLinearMap.ext
  intro q
  simp only [matrix_apply,components,k_period x,p_period x,N,T_period x]

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.components_smul
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.matrix_apply
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.matrix_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.matrix_period
