import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

noncomputable section
namespace LengthGrowth.RotatingFront.Rows

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {A : ℂ → V →L[ℂ] V} {s : Set ℂ}

/-- In a fixed basis, each matrix entry is a continuous linear observation
of the analytic operator family. The Leibniz formula is a finite polynomial. -/
theorem analytic_det (hA : AnalyticOnNhd ℂ A s) :
    AnalyticOnNhd ℂ (fun z => LinearMap.det (A z).toLinearMap) s := by
  let b := Module.finBasis ℂ V
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply',LinearMap.toMatrix_apply]
  apply Finset.analyticOnNhd_fun_sum
  intro σ _
  apply analyticOnNhd_const.mul
  apply Finset.analyticOnNhd_fun_prod
  intro i _ z hz
  let entry := (b.coord (σ i)).toContinuousLinearMap.comp
    (ContinuousLinearMap.apply ℂ V (b i))
  exact (entry.analyticAt (A z)).comp (hA z hz)

theorem det_ne_iff (T : V →L[ℂ] V) :
    LinearMap.det T.toLinearMap ≠ 0 ↔ Function.Injective T := by
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot]
  rfl

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.analytic_det
#print axioms LengthGrowth.RotatingFront.Rows.det_ne_iff
