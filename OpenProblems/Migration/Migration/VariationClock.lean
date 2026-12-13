import Migration.VariationTimeInverse
import Migration.ContinuationCanonical

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open GeometricRate

/-- All curves in the family use the same physical observation interval.
Only inverse values on its interior are needed. -/
theorem family_clock {r : ℝ → ℝ} {θ : ℝ → ℝ → ℝ → ℝ} {T H : ℝ}
    (paths : ∀ s, PhasePath H (θ s)) (hr : ∀ s, 0 < r s)
    (later : ∀ s, T < runTime (r s) (θ s) H)
    (sm : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => runTime (r z.1) (θ z.1) z.2)
      ((univ : Set ℝ) ×ˢ Ioo 0 H)) :
    ∃ c : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry c) ((univ : Set ℝ) ×ˢ Ioo 0 T) ∧
        ∀ s, ∀ t ∈ Ioo 0 T, c s t ∈ Ioo 0 H ∧ runTime (r s) (θ s) (c s t) = t := by
  let clock := fun s => runTime (r s) (θ s)
  let c := fun s => Function.invFun (clock s)
  have inc (s : ℝ) : StrictMono (clock s) := (paths s).clock_strict (hr s)
  have pos (s : ℝ) (u : ℝ) (_ : u ∈ Ioo 0 H) : 0 < deriv (clock s) u := by
    rw [show clock s = runTime (r s) (θ s) from rfl, ((paths s).clock_rate (r s) u).deriv]
    exact pow_pos (metric_positive (hr s) (θ s) u) 4
  have read (s t : ℝ) (ht : t ∈ Ioo 0 T) :
      c s t ∈ Ioo 0 H ∧ clock s (c s t) = t := by
    have lo : clock s 0 < t := (runTime_zero (r s) (θ s)).trans_lt ht.1
    have hi : t < clock s H := ht.2.trans (later s)
    have hH : 0 < H := (inc s).lt_iff_lt.mp (lo.trans hi)
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc hH.le ((paths s).clock_cont (r s)).continuousOn
      (show t ∈ Icc (clock s 0) (clock s H) from ⟨lo.le,hi.le⟩)
    have e : clock s (c s t) = t := Function.invFun_eq (f := clock s) ⟨u, hu⟩
    exact ⟨⟨(inc s).lt_iff_lt.mp (lo.trans_eq e.symm),
      (inc s).lt_iff_lt.mp (e.trans_lt hi)⟩, e⟩
  exact ⟨c, smooth_clock_inverse (T := clock) (c := c) (isOpen_univ.prod isOpen_Ioo)
    sm inc pos (fun z hz => read z.1 z.2 hz.2), read⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.family_clock

