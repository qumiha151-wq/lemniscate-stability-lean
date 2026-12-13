import Migration.LabelRms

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


namespace Panel
open Evolution

open LabelTable
set_option maxRecDepth 8192

private theorem last_slope :
    (guard * (row ⟨453,by decide⟩).refCap + 1 / 10^10) * (row ⟨453,by decide⟩).root ≤ 7 := by
  have eq : row ⟨453,by decide⟩ =
      ⟨9193439895775937,1000000000000000,718697661616261,500000000000000,18741,4096⟩ := by
    rfl
  rw [eq]
  norm_num [Row.refCap,Row.root,LabelTable.guard]

/-- No additional slope estimate at the terminal endpoint. -/
theorem Enclosed.last_slope_bound {P : Panel} (shape : P.Enclosed ⟨453,by decide⟩)
    (x : ℝ) (hx : x ∈ Icc 0 period) : |deriv (P.f 0) x| ≤ 7 := by
  let D := fderiv ℝ (Function.uncurry P.f)
  have eq : (fun a => deriv (P.f a) x) = (fun a => D (a,x) (0,1)) := by
    funext a
    have d : HasFDerivAt (Function.uncurry P.f) (D (a,x)) (a,x) :=
      (P.sf.differentiable (by simp) _).hasFDerivAt
    exact (d.comp_hasDerivAt x
      ((hasDerivAt_const x a).prodMk (hasDerivAt_id x))).deriv
  have cf : Continuous (fun a => deriv (P.f a) x) := by
    rw [eq]
    have c : Continuous D := P.sf.continuous_fderiv (by simp)
    exact (c.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have sub : Ioc 0 P.S ⊆ {a | |deriv (P.f a) x| ≤ 7} :=
    fun s hs => (shape.slope s hs x hx).trans last_slope
  have cl := closure_minimal sub (isClosed_le cf.abs continuous_const)
  rw [closure_Ioc P.size.ne] at cl
  exact cl P.start

end Panel

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Enclosed.last_slope_bound
