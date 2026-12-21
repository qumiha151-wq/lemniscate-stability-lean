import Migration.Carrier.CellControl

/-! # Openness of the starting embedding and continuity of its length -/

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

structure Track (F : A → ℝ → ℂ) : Prop where
  per : ∀ t, Function.Periodic (F t) (2*π)
  reg : ∀ t, ContDiff ℝ 1 (F t)
  cont : Continuous (Function.uncurry F)
  speed : Continuous (fun z : A × ℝ => deriv (F z.1) z.2)

theorem Track.embedded (h : Track F) (e : Embedded (F t)) :
    ∀ᶠ s in 𝓝 t, Embedded (F s) := by
  obtain ⟨ε,p,k⟩ := e.perturb
  filter_upwards [uniform_cell (F := fun s => deriv (F s)) h.speed t p] with s j
  exact k _ (h.per s) (h.reg s) (reduce (periodic_d (h.per s)) (periodic_d e.per) j)

theorem Track.length (h : Track F) : Continuous (fun s => Repeat.length (F s)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun s x => ‖deriv (F s) x‖) h.speed.norm continuous_const

theorem extrema (u : ‖v‖ = 1) (h : Continuous (Function.uncurry F)) :
    Continuous (fun s => top v (F s)) ∧ Continuous (fun s => bottom v (F s)) := by
  have c (s : A) : Continuous (F s) := h.comp (continuous_const.prodMk continuous_id)
  have j (s : A) {ε : ℝ} (p : 0 < ε) :
      ∀ᶠ t in 𝓝 s, dist (top v (F t)) (top v (F s)) < ε ∧
        dist (bottom v (F t)) (bottom v (F s)) < ε := by
    filter_upwards [uniform_cell h s (half_pos p)] with t k
    have i : Near (F t) (F s) (ε/2) := Near.of_same (fun x r => (k x r).le)
    have l : Near (F s) (F t) (ε/2) := Near.of_same (fun x r => by rw [dist_comm]; exact (k x r).le)
    rw [Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
    exact ⟨by constructor <;> linarith [i.top_le u (c t) (c s),l.top_le u (c s) (c t)],
      by constructor <;> linarith [i.bottom_le u (c t) (c s),l.bottom_le u (c s) (c t)]⟩
  exact ⟨continuous_iff_continuousAt.mpr fun s =>
    Metric.tendsto_nhds.mpr fun _ p => (j s p).mono fun _ k => k.1,
    continuous_iff_continuousAt.mpr fun s =>
    Metric.tendsto_nhds.mpr fun _ p => (j s p).mono fun _ k => k.2⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Track.embedded
#print axioms MigrationGeometry.Carrier.Gap.Track.length
#print axioms MigrationGeometry.Carrier.Gap.extrema
