import Migration.QuarterReferenceJets

/-! The physical clock is estimated through the mean stress on the full
native slab, directly from the reconstructed angle. -/

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngleRecovery
set_option maxHeartbeats 1300000

private theorem stress_bounds {z : Spectrum width} {t x : ℝ} (j : JetBounds z t x) :
    -(966^4/2) ≤ stress (θ z t) x ∧ stress (θ z t) x ≤ 185001^2 := by
  have b := pow_le_pow_left₀ (abs_nonneg _) j.second_cap 2
  have a := pow_le_pow_left₀ (abs_nonneg _) j.first_cap 4
  rw [sq_abs] at b
  rw [Even.pow_abs (by decide : Even 4)] at a
  unfold stress
  constructor
  · linarith only [a,sq_nonneg (iteratedDeriv 2 (θ z t) x)]
  · linarith only [b,show 0 ≤ iteratedDeriv 1 (θ z t) x ^ 4 by positivity]

theorem Tracked.mean_bounds {z : Spectrum width} (tr : Tracked z)
    (t : ℝ) (ht : t ∈ Icc 0 width) :
    -(966^4/2) ≤ average (stress (θ z t)) ∧ average (stress (θ z t)) ≤ 185001^2 := by
  have c := continuous_stress (tr.native.2.2.2.2.1.slice t ht)
  have low := intervalIntegral.integral_mono_on (μ:=volume) PhysicalModes.period_pos.le
    (intervalIntegrable_const (c:=-(966^4/2:ℝ))) (c.intervalIntegrable ..)
    (fun s _ => (stress_bounds (tr.jets t ht s)).1)
  have up := intervalIntegral.integral_mono_on (μ:=volume) PhysicalModes.period_pos.le
    (c.intervalIntegrable ..) (intervalIntegrable_const (c:=(185001:ℝ)^2))
    (fun s _ => (stress_bounds (tr.jets t ht s)).2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at low
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at up
  exact ⟨(le_div_iff₀ PhysicalModes.period_pos).mpr low,(div_le_iff₀ PhysicalModes.period_pos).mpr up⟩

private theorem log_lower {h : ℝ} {g : ℝ → ℝ} (c : Continuous g) (b : ℝ)
    (rate : ∀ t ∈ Ioo 0 h, b ≤ deriv g t ∧ DifferentiableAt ℝ g t)
    (t : ℝ) (ht : t ∈ Icc 0 h) : b*t ≤ g t-g 0 := by
  conv_lhs => rhs; rw [←sub_zero t]
  have incl : ∀ u ∈ interior (Icc 0 t), u ∈ Ioo 0 h := by
    rw [interior_Icc]
    exact fun _ i => ⟨i.1,i.2.trans_le ht.2⟩
  apply (convex_Icc 0 t).mul_sub_le_image_sub_of_le_deriv c.continuousOn
    (fun u hu => (rate u (incl u hu)).2.differentiableWithinAt)
    (fun u hu => (rate u (incl u hu)).1) 0 (left_mem_Icc.mpr ht.1) t (right_mem_Icc.mpr ht.1) ht.1

theorem Tracked.metric_bounds {z : Spectrum width} (tr : Tracked z)
    (t : ℝ) (ht : t ∈ Icc 0 width) : 7.95 ≤ metric z t ∧ metric z t ≤ 8.45 := by
  obtain ⟨_,r₀,rc,rp,S,_⟩ := tr.native
  let g := fun s => Real.log (metric z s)
  have c : Continuous g := rc.log (fun s => (rp s).ne')
  have d (s : ℝ) (hs : s ∈ Ioo 0 width) :
      HasDerivAt g (-average (stress (θ z s))) s := by
    apply ((S.radiusRate s hs).log (rp s).ne').congr_deriv
    field_simp [(rp s).ne']
  have low := log_lower c (-(185001^2)) (fun s hs => by
    rw [(d s hs).deriv]
    exact ⟨neg_le_neg (tr.mean_bounds s (Ioo_subset_Icc_self hs)).2,(d s hs).differentiableAt⟩) t ht
  have up := log_lower c.neg (-(966^4/2)) (fun s hs => by
    rw [(d s hs).neg.deriv,neg_neg]
    exact ⟨(tr.mean_bounds s (Ioo_subset_Icc_self hs)).1,(d s hs).neg.differentiableAt⟩) t ht
  have l := Real.add_one_le_exp (g t-g 0)
  have u := Real.add_one_le_exp (g 0-g t)
  rw [show Real.exp (g t-g 0) = metric z t / metric z 0 by
    rw [Real.exp_sub];simp only [g,Real.exp_log (rp _)]] at l
  rw [show Real.exp (g 0-g t) = metric z 0 / metric z t by
    rw [Real.exp_sub];simp only [g,Real.exp_log (rp _)]] at u
  have tw := ht.2.trans_eq width_dyadic_exact
  have a : 0.996 ≤ metric z t / metric z 0 := by linarith only [tw,low,l]
  have b : 0.95 ≤ metric z 0 / metric z t := by
    change _ ≤ -g t- -g 0 at up
    linarith only [tw,up,u]
  have p := (le_div_iff₀ (rp 0)).mp a
  have q := (le_div_iff₀ (rp t)).mp b
  rw [r₀] at p q
  have top := (ExactInitial.certified_initial_metric initialFrame zero_lt_one rfl rfl 0).2.1
  constructor
  · linarith only [p,initial_speed]
  · linarith only [q,(abs_le.mp top).2]

theorem Tracked.physical_time_bounds {z : Spectrum width} (tr : Tracked z) :
    45/10^11 ≤ physicalTime z ∧ physicalTime z ≤ 6/10^10 := by
  have c : Continuous (fun t => (metric z t)^4) := tr.native.2.2.1.pow 4
  have low := intervalIntegral.integral_mono_on (μ:=volume) width_pos.le
    (intervalIntegrable_const (c:=(7.95:ℝ)^4)) (c.intervalIntegrable ..)
    (fun t ht => pow_le_pow_left₀ (by norm_num) (tr.metric_bounds t ht).1 4)
  have up := intervalIntegral.integral_mono_on (μ:=volume) width_pos.le
    (c.intervalIntegrable ..) (intervalIntegrable_const (c:=(8.45:ℝ)^4))
    (fun t ht => pow_le_pow_left₀ (tr.native.2.2.2.1 t).le (tr.metric_bounds t ht).2 4)
  refine ⟨le_trans ?_ low, le_trans up ?_⟩ <;>
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,width_dyadic_exact] <;> norm_num

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Tracked.physical_time_bounds
