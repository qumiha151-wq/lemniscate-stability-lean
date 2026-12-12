import LengthGrowth.ActualFlow.RowsKernel
import LengthGrowth.ActualFlow.RowsCompact
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

/-- Integral operators with square-integrable kernels, without topological
or separability hypotheses on either underlying measurable space. -/
theorem kernel_compact {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {k : X × Y → ℂ}
    (hk : MemLp k 2 (μ.prod ν)) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ, IsCompactOperator T ∧
      ∀ v : Lp ℂ 2 ν, ⇑(T v) =ᵐ[μ] fun x => ∫ y, k (x,y) * v y ∂ν := by
  obtain ⟨R,hR,he⟩ := kernel_rows hk
  refine ⟨lift (hR.toLp _),lift_compact _,fun v => ?_⟩
  filter_upwards [lift_apply (hR.toLp _) v,hR.coeFn_toLp,he] with x hx hr ha
  rw [hx,hr,ha]

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.kernel_compact
