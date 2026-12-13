import Migration.ContinuationHorizon

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes

private theorem phase_position_bound {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (x : ℝ) :
    (f x)^2 ≤ 2 * jetEn 0 f + jetEn 1 f := by
  let v := iteratedDeriv 1 f
  have cv : Continuous v := smooth_jet sm 1
  have cf : Continuous (fun x => (f x)^2) := sm.continuous.pow _
  have cs : Continuous (fun x => (v x)^2) := cv.pow _
  obtain ⟨y,_,miny⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr period_pos.le) cf.continuousOn
  have low : (f y)^2 ≤ jetEn 0 f := by
    have e := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
      (intervalIntegrable_const (c:=(f y)^2)) (cf.intervalIntegrable ..) (fun z hz => miny hz)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at e
    rw [jetEn, iteratedDeriv_zero]
    have one : 1 ≤ period := by unfold period; linarith only [Real.pi_gt_three]
    exact (le_mul_of_one_le_left (sq_nonneg _) one).trans e
  obtain ⟨z,hz,hxz⟩ := per.exists_mem_Ico period_pos x y
  let g := fun u => (f u)^2 + (v u)^2
  have pg : Function.Periodic g period := by
    intro s
    unfold g v
    rw [per s, periodic_jet per 1 s]
  have cg : Continuous g := cf.add cs
  have dg : Continuous (fun u => 2 * f u * v u) :=
    (sm.continuous.const_mul 2).mul cv
  have der (s : ℝ) : HasDerivAt (fun u => (f u)^2) (2*f s*v s) s := by
    have ds : HasDerivAt f (v s) s := by simpa only [iteratedDeriv_zero] using diff_jet sm 0 s
    apply (ds.pow 2).congr_deriv
    norm_num
  have bound : (f x)^2 - (f y)^2 ≤ jetEn 0 f + jetEn 1 f := by
    rw [hxz, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=y) (b:=z)
      (fun u _ => der u) (dg.intervalIntegrable ..)]
    have le := intervalIntegral.integral_mono_on (μ:=volume) hz.1
      (dg.intervalIntegrable ..) (cg.intervalIntegrable ..)
      (fun u _ => show 2*f u*v u ≤ g u by unfold g; nlinarith only [sq_nonneg (f u-v u)])
    apply le.trans
    have up := intervalIntegral.integral_mono_interval (μ:=volume) (f:=g)
      le_rfl hz.1 hz.2.le (Filter.Eventually.of_forall fun s => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (cg.intervalIntegrable ..)
    rw [pg.intervalIntegral_add_eq y 0, zero_add] at up
    unfold g at up
    rw [intervalIntegral.integral_add (cf.intervalIntegrable 0 period) (cs.intervalIntegrable 0 period)] at up
    rw [jetEn, iteratedDeriv_zero]
    exact up
  linarith only [bound, low]

/-- An all-label bound with a constant independent of the smooth phase. -/
theorem phase_sup_energy_three {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (x : ℝ) :
    (f x)^2 + (iteratedDeriv 1 f x)^2 ≤ 3 * (jetEn 0 f + jetEn 2 f) := by
  have pos := phase_position_bound sm per x
  obtain ⟨y,hy,e⟩ := (periodic_jet per 1).exists_mem_Ico₀ period_pos x
  have slope : (iteratedDeriv 1 f x)^2 ≤ jetEn 1 f + jetEn 2 f := by
    rw [e]
    simpa using first_jet_young sm per y ⟨hy.1,hy.2.le⟩ 1 zero_le_one
  have mid : 2 * jetEn 1 f ≤ jetEn 0 f + jetEn 2 f := by
    apply le_of_sq_le_sq _ (add_nonneg (jetEn_nonneg _ _) (jetEn_nonneg _ _))
    have q := jet_interpolation sm per 0
    norm_num only [Nat.reduceAdd] at q
    nlinarith only [q, sq_nonneg (jetEn 0 f - jetEn 2 f)]
  linarith only [pos, slope, mid, jetEn_nonneg 2 f]

theorem phase_sup_energy {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (x : ℝ) :
    (f x)^2 + (iteratedDeriv 1 f x)^2 ≤ 256 * (jetEn 0 f + jetEn 2 f) :=
  (phase_sup_energy_three sm per x).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (add_nonneg (jetEn_nonneg _ _) (jetEn_nonneg _ _)))

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.phase_sup_energy_three
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.phase_sup_energy
