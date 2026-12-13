import Migration.VariationClock

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open GeometricRate

/-- The inverse clock is jointly continuous up to physical time zero.
Only interior smoothness of the forward clock is required. -/
theorem continuous_clock {r : ℝ → ℝ} {θ : ℝ → ℝ → ℝ → ℝ} {T H : ℝ}
    (h : 0 < H) (paths : ∀ s, PhasePath H (θ s)) (hr : ∀ s, 0 < r s)
    (later : ∀ s, T < runTime (r s) (θ s) H)
    (sm : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => runTime (r z.1) (θ z.1) z.2)
      ((univ : Set ℝ) ×ˢ Ioo 0 H)) :
    ∃ c : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry c) ((univ : Set ℝ) ×ˢ Ico 0 T) ∧
        ∀ s, ∀ t ∈ Ico 0 T, c s t ∈ Icc 0 H ∧ runTime (r s) (θ s) (c s t) = t := by
  let clock := fun s => runTime (r s) (θ s)
  let c := fun s => Function.invFun (clock s)
  have inc (s : ℝ) : StrictMono (clock s) := (paths s).clock_strict (hr s)
  have zero (s : ℝ) : clock s 0 = 0 := runTime_zero _ _
  have read (s t : ℝ) (ht : t ∈ Ico 0 T) :
      c s t ∈ Icc 0 H ∧ clock s (c s t) = t := by
    obtain ⟨u, hu, eu⟩ := intermediate_value_Icc h.le ((paths s).clock_cont (r s)).continuousOn
      (show t ∈ Icc (clock s 0) (clock s H) from
        ⟨(zero s).trans_le ht.1, (ht.2.trans (later s)).le⟩)
    have e : clock s (c s t) = t := Function.invFun_eq (f := clock s) ⟨u,eu⟩
    exact ⟨((inc s).injective (e.trans eu.symm)).symm ▸ hu,e⟩
  refine ⟨c, ?_, read⟩
  intro z hz
  rcases hz.2.1.eq_or_lt with init | interior
  · have origin : c z.1 z.2 = 0 :=
      (inc z.1).injective ((read z.1 z.2 hz.2).2.trans (init.symm.trans (zero z.1).symm))
    apply Metric.continuousWithinAt_iff'.mpr
    intro ε he
    obtain ⟨η,hη,bη⟩ := exists_between (lt_min h he)
    have nh : ((univ : Set ℝ) ×ˢ Ioo 0 H) ∈ 𝓝 (z.1,η) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,hη,lt_min_iff.mp bη |>.1⟩
    have ct : ContinuousAt (fun y : ℝ × ℝ => clock y.1 η) z :=
      (sm.continuousOn.continuousAt nh).comp (f := fun y : ℝ × ℝ => (y.1,η))
        (continuous_fst.prodMk continuous_const).continuousAt
    have lo : z.2 < clock z.1 η := init.symm.trans_lt
      ((zero z.1).symm.trans_lt (inc z.1 hη))
    have near : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.2 < clock y.1 η :=
      continuousAt_snd.eventually_lt ct lo
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy yt
    obtain ⟨bound, value⟩ := read y.1 y.2 yt.2
    change dist (c y.1 y.2) (c z.1 z.2) < ε
    rw [origin, Real.dist_eq, sub_zero, abs_of_nonneg bound.1]
    exact ((inc y.1).lt_iff_lt.mp (value.trans_lt hy)).trans (lt_min_iff.mp bη).2
  · obtain ⟨d, cd, hd⟩ := family_clock paths hr later sm
    have nh : ((univ : Set ℝ) ×ˢ Ioo 0 T) ∈ 𝓝 z :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨hz.1,interior,hz.2.2⟩
    have eq : Function.uncurry d =ᶠ[𝓝 z] Function.uncurry c := by
      filter_upwards [nh] with y hy
      exact (inc y.1).injective ((hd y.1 y.2 hy.2).2.trans
        (read y.1 y.2 ⟨hy.2.1.le,hy.2.2⟩).2.symm)
    exact ((cd.continuousOn.continuousAt nh).congr eq).continuousWithinAt

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.continuous_clock

