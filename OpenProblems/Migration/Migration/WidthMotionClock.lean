import Migration.IntrinsicForceMotion
import Migration.MaximumAreaCenter
import Mathlib.Analysis.MeanInequalities

noncomputable section
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {I : Set ℝ} (c : SmoothPeriodicImmersion I)

/-- The forward mean of any envelope of the actual speed bounds the
displacement of each material label, including on intervals with endpoints. -/
theorem displacement_le_integrated_speed (hf : c.IsNormalFEF) {s t : ℝ}
    (st : s≤t) (slab : Icc s t ⊆ I) (u : ℝ) {V : ℝ → ℝ}
    (regular : ContinuousOn V (Icc s t))
    (bound : ∀x∈Icc s t, |force (c.position x) u|≤V x) :
    ‖c.position t u - c.position s u‖ ≤ ∫ x in s..t,V x := by
  have cv : ContinuousOn (fun x=>c.velocity x u) (Icc s t) :=
    c.velocity_joint_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨slab hx,mem_univ u⟩)
  have ident := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le st
    (f:=fun x=>c.position x u) (f':=fun x=>c.velocity x u)
    (fun x hx=>(c.position_time_hasDerivAt (slab hx) u).continuousAt.continuousWithinAt)
    (fun x hx=>c.position_time_hasDerivAt (slab ⟨hx.1.le,hx.2.le⟩) u)
    (cv.intervalIntegrable_of_Icc st)
  rw [←ident]
  apply (intervalIntegral.norm_integral_le_integral_norm (μ:=volume) st).trans
  apply intervalIntegral.integral_mono_on st (cv.norm.intervalIntegrable_of_Icc st)
    (regular.intervalIntegrable_of_Icc st)
  intro x hx
  simpa only [c.velocity_eq_normal hf (slab hx) u,norm_smul,Real.norm_eq_abs,abs_neg,
    normal_unit (c.immersion x (slab hx)),mul_one] using bound x hx

/-- A single center from the starting curve survives every later comparison
whose forward average material speed times elapsed time is at most W/12. -/
theorem common_disk_of_forward_speed (hf : c.IsNormalFEF) {s W : ℝ}
    (hs : s∈I) (positive : 0<W)
    (width : ∀e:ℂ, ‖e‖=1 → ∃x∈c.position s '' Icc 0 c.period,
      ∃y∈c.position s '' Icc 0 c.period, W ≤ inner ℝ e x-inner ℝ e y) :
    ∃z:ℂ, ∀ {t m : ℝ} {V : ℝ → ℝ}, s≤t → Icc s t⊆I → ContinuousOn V (Icc s t) →
      (∀x∈Icc s t, ∀u∈Icc 0 c.period, |force (c.position x) u|≤V x) →
      (∫x in s..t,V x)≤(t-s)*m → (t-s)*m≤W/12 →
      Metric.closedBall z (W/6)⊆convexHull ℝ (c.position t '' Icc 0 c.period) := by
  have compact : IsCompact (c.position s '' Icc 0 c.period) :=
    isCompact_Icc.image (c.position_slice_smooth hs).continuous
  obtain ⟨z,center⟩ := exists_center_of_uniform_width compact positive width
  refine ⟨z,?_⟩
  intro t m V st slab regular forceBound average time x hx
  apply mem_convexHull_of_surrounding_directions
  intro e he
  obtain ⟨_,⟨u,hu,rfl⟩,margin⟩:=center e he
  have close := (c.displacement_le_integrated_speed hf st slab u regular
    (fun v hv=>forceBound v hv u hu)).trans (average.trans time)
  rw [norm_sub_rev] at close
  have dist : ‖x-z‖≤W/6 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
  have estimate (v w:ℂ) : inner ℝ e v-inner ℝ e w≤‖v-w‖ := by
    rw [←inner_sub_right]
    simpa only [he,one_mul] using real_inner_le_norm e (v-w)
  refine ⟨c.position t u,⟨u,hu,rfl⟩,?_⟩
  linarith only [positive,margin,(estimate x z).trans dist,(estimate _ _).trans close]

end MigrationGeometry.Flow.SmoothPeriodicImmersion
namespace MigrationGeometry

/-- The exponents 5 and 12/7 give the reciprocal time exponent 60/47. -/
theorem width_speed_budget {w v : ℝ} (wp : 0≤w) (vp : 0≤v) :
    (w*v)^(60/47:ℝ) ≤ (12/47:ℝ)*w^5 + (35/47:ℝ)*v^(12/7:ℝ) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁:=(12/47:ℝ)) (w₂:=(35/47:ℝ))
    (p₁:=w^(5:ℝ)) (p₂:=v^(12/7:ℝ)) (by norm_num) (by norm_num)
    (Real.rpow_nonneg wp _) (Real.rpow_nonneg vp _) (by norm_num)
  rw [←Real.rpow_mul wp,←Real.rpow_mul vp] at h
  rw [Real.mul_rpow wp vp]
  norm_num at h ⊢
  exact h

/-- A measurable reciprocal delay dominated by the product of an inverse
width and a forward speed envelope inherits the corresponding tail integral. -/
theorem integrable_delay_budget {s : ℝ} {w v b : ℝ → ℝ}
    (reg : Measurable b) (nb : ∀t∈Ioi s, 0≤b t) (nw : ∀t∈Ioi s, 0≤w t)
    (nv : ∀t∈Ioi s, 0≤v t) (bound : ∀t∈Ioi s, b t≤w t*v t)
    (width : IntegrableOn (fun t=>w t^5) (Ioi s))
    (speed : IntegrableOn (fun t=>v t^(12/7:ℝ)) (Ioi s)) :
    IntegrableOn (fun t=>b t^(60/47:ℝ)) (Ioi s) := by
  have major := (width.const_mul (12/47:ℝ)).add (speed.const_mul (35/47:ℝ))
  have hp : 0≤(60/47:ℝ) := by norm_num
  apply major.mono' (by fun_prop)
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (nb t ht) _)]
  exact (Real.rpow_le_rpow (nb t ht) (bound t ht) (by norm_num)).trans
    (width_speed_budget (nw t ht) (nv t ht))

/-- Starts failing either scale threshold have finite logarithmic measure
whenever their reciprocal-time density is controlled by integrable tails. -/
theorem logarithmic_exception_budget {s : ℝ} (sp : 0<s) {bad : Set ℝ}
    {g : ℝ → ℝ} (gm : Measurable g) (ig : IntegrableOn g (Ioi s))
    (cost : ∀t∈bad, s<t ∧ 1≤g t*t) :
    IntegrableOn (fun t:ℝ=>1/t) bad := by
  let H := {t∈Ioi s | 1≤g t*t}
  have hm : MeasurableSet H := measurableSet_Ioi.inter (measurableSet_le measurable_const (gm.mul measurable_id))
  have major := ig.mono_set (show H⊆Ioi s from fun _ h=>h.1)
  have small : IntegrableOn (fun t:ℝ=>1/t) H := by
    apply major.mono' (by fun_prop)
    apply ae_restrict_of_forall_mem hm
    intro t ht
    have tp := sp.trans ht.1
    rw [Real.norm_of_nonneg (one_div_pos.mpr tp).le]
    exact (div_le_iff₀ tp).mpr ht.2
  exact small.mono_set cost

end MigrationGeometry
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.common_disk_of_forward_speed
#print axioms MigrationGeometry.width_speed_budget
#print axioms MigrationGeometry.integrable_delay_budget
