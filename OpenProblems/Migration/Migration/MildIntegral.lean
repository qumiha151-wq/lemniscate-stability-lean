import Migration.MildTrace
import Migration.MildEndpoint
import Migration.MildBarrier

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {a b : ℝ} {u g : ℝ → ℝ → ℂ}

/-- Pointwise Duhamel estimate. The source may have a singular majorant
at either endpoint. Only its primitive must extend continuously. -/
theorem ModePath.envelope (p : ModePath a b u g) (hab : a ≤ b)
    (sa : ContDiff ℝ ∞ (u a)) (pa : Function.Periodic (u a) period)
    (sb : ContDiff ℝ ∞ (u b)) (pb : Function.Periodic (u b) period)
    (m : ℕ) (x : ℝ) {P dP : ℝ → ℝ} (cp : ContinuousOn P (Icc a b))
    (hp : ∀ s ∈ Ioo a b, HasDerivAt P (dP s) s)
    (cost : ∀ᶠ T in 𝓝[>] b, ∀ s ∈ Ioo a b, ‖readout m (T-s) (g s) x‖ ≤ dP s) :
    ‖iteratedDeriv m (u b) x - readout m (b-a) (u a) x‖ ≤ P b - P a := by
  have bounds : ∀ᶠ T in 𝓝[>] b, ‖readout m (T-b) (u b) x -
      readout m (T-a) (u a) x‖ ≤ P b - P a := by
    filter_upwards [cost,self_mem_nhdsWithin] with T co ht
    obtain ⟨c,d⟩ := p.backward m x (show b < T from ht)
    exact segment_bound hab c cp d hp co
  have tend (s : ℝ) (hs : s ≤ b) :
      Tendsto (fun T => T-s) (𝓝[>] b) (𝓝[Ici 0] (b-s)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto (fun T : ℝ => T-s) (𝓝 b) (𝓝 (b-s)) from
          (continuousAt_id.sub continuousAt_const)))
    · filter_upwards [self_mem_nhdsWithin] with T ht
      exact sub_nonneg.mpr (hs.trans (show b < T from ht).le)
  have cb := ((readout_cont sb pb m x) (b-b) (show 0 ≤ b-b by simp)).tendsto.comp (tend b le_rfl)
  have ca := ((readout_cont sa pa m x) (b-a) (sub_nonneg.mpr hab)).tendsto.comp (tend a hab)
  have l := le_of_tendsto (cb.sub ca).norm bounds
  simpa only [sub_self, readout_zero sb pb m x] using l

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.ModePath.envelope
