import Migration.FourierEarly000Bound
import Migration.FourierEarlyChart

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw FourierWitness FourierWitness.Radix
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem archived_clock : earlyClocks[0]?=some (4096,1057748) ∧ clock=(4096:ℝ)/1057748 := by
  constructor
  · rfl
  · norm_num [clock]
theorem actual_immersion (j : Fin 2) (t : ℝ) : ChartEstimate clock (RiccatiRows.EarlyFallback.envelope (fallback j)) (spatialField angle 144115188075855872 1 t 1) (spatialField angle 144115188075855872 2 t 1) := by
  have member : fallback j∈RiccatiRows.rows.take 92 := List.mem_of_getElem? (show (RiccatiRows.rows.take 92)[0+j.val]?=some (fallback j) by fin_cases j <;> rfl)
  apply chart_of_spatial clock _ t angle 144115188075855872 _ (early_envelope_le_eleven _ member) (full_period_budget j t)
  rw [archived_clock.2]
  exact real_clock (List.mem_of_getElem? archived_clock.1)

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
