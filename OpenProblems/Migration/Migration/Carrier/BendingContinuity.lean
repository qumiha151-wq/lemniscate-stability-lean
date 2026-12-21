import Migration.Carrier.WindowOpenness

/-! # Joint continuity of two spatial derivatives controls energy at a restart -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {A : Type} [TopologicalSpace A] {F : A → ℝ → ℂ} {t : A}

structure RegularTrack (F : A → ℝ → ℂ) : Prop extends Track F where
  nonzero : ∀ s x, deriv (F s) x ≠ 0
  second : Continuous (fun z : A × ℝ => deriv (deriv (F z.1)) z.2)

theorem RegularTrack.energy (h : RegularTrack F) :
    Continuous (fun s => Repeat.energy (F s)) := by
  have k : Continuous (fun z : A × ℝ => density (data (F z.1) z.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (density_cont (d := data (F z.1) z.2) (h.nonzero z.1 z.2)).comp
      (f := fun u : A × ℝ => data (F u.1) u.2) (h.speed.prodMk h.second).continuousAt
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun s x => density (data (F s) x)) k continuous_const).div_const _

theorem Window.restart (w : Window v r B a (F t) Y) (h : RegularTrack F)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ s in 𝓝 t, Window v r B a (F s) Y ∧ |length (F s) - length (F t)| < ε ∧
      |energy (F s) - energy (F t)| < ε := by
  filter_upwards [w.open_start h.toTrack,
    Metric.tendsto_nhds.mp (h.length.continuousAt (x := t)) ε e,
    Metric.tendsto_nhds.mp (h.energy.continuousAt (x := t)) ε e] with s j k l
  exact ⟨j,by simpa only [Real.dist_eq] using k,by simpa only [Real.dist_eq] using l⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.RegularTrack.energy
#print axioms MigrationGeometry.Carrier.Gap.Window.restart
