import Migration.Carrier.UniformOnSlice

/-! # Continuity of the width and the geometric energy at the initial time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable {U : ℝ → Slice} {X Y : ℝ → ℝ → ℝ} {P t s : ℝ}

theorem cell_integral_cont {F : ℝ → ℝ → ℝ} (c : Continuous (Function.uncurry F)) :
    Continuous (fun t => ∫ s in (0:ℝ)..2*π, F t s) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have k (r : ℝ) : Continuous (F r) := section_cont fun s => c.continuousAt
  have p := period_pos
  filter_upwards [uniform_strip cell_compact c t (show 0 < ε/2/(2*π) by positivity)] with x h
  simp only [Real.dist_eq]
  rw [← intervalIntegral.integral_sub ((k x).intervalIntegrable _ _) ((k t).intervalIntegrable _ _)]
  apply lt_of_le_of_lt ((prim_le ((k x).sub (k t)) ⟨p.le,le_rfl⟩).trans
    (area_le_const ((k x).sub (k t)) p.le (fun s u => (h s u).le)))
  rw [mul_div_cancel₀ _ p.ne']
  exact half_lt_self e

theorem Motion.width_cont (m : Motion U P X Y) : Continuous (fun t => (U t).span) := by
  apply peak_cont (g := fun t z => (U t).θ z.1 - (U t).θ z.2)
    (cell_compact.prod cell_compact) ⟨(0,0),left_mem,left_mem⟩
  exact (m.rt.cont.comp (continuous_fst.prodMk continuous_snd.fst)).sub
    (m.rt.cont.comp (continuous_fst.prodMk continuous_snd.snd))

theorem Motion.energy_cont (m : Motion U P X Y) : Continuous (fun t => (U t).energy) :=
  (cell_integral_cont (F := fun t s => (U t).σ s * (U t).k s^2)
    (m.rs.mul m.rk.square).cont).div_const _

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.Motion.width_cont
#print axioms MigrationGeometry.Carrier.Slice.Motion.energy_cont
