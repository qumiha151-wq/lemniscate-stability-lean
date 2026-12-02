import LengthGrowth.ActualFlow.MaterialForceSpeedBudget

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

/-- The common envelope has integrable 12/7 power on every positive tail. -/
theorem materialSpeedEnvelope_power_integrableOn (flow : c.IsNormalFEF) {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun t => (c.materialSpeedEnvelope t)^(12/7:ℝ)) (Ioi a) := by
  let B := fun t => c.dissipation t+(c.dissipation t)^(-(2/3):ℝ)*c.forceSecondMass t
  have iB : IntegrableOn B (Ioi a) := (c.force_dissipation_tail_integrable flow ha).add
    (c.actual_force_weighted_tail_integrable flow ha)
  obtain ⟨M,_,cap⟩ := c.force_dissipation_tail_bound flow (fun _ ht => c.actual_force_dissipation_rate flow ht) ha
  have cp := c.materialSpeedEnvelope_smooth.continuousOn.mono (Ioi_subset_Ioi ha.le)
  have ms := (cp.rpow_const (fun _ _ => Or.inr (by norm_num : (0:ℝ)≤12/7))).aestronglyMeasurable
    (μ:=volume) measurableSet_Ioi
  apply (iB.const_mul ((2+M^(1/60:ℝ))^(12/7:ℝ))).mono' ms
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have tp := ha.trans ht
  have dp := c.force_dissipation_pos tp.le
  have bp : 0≤B t := add_nonneg dp.le
    (mul_nonneg (Real.rpow_nonneg dp.le _) (c.forceSecondMass_nonneg t))
  have dm := Real.rpow_le_rpow dp.le (cap t ht.le) (by norm_num : (0:ℝ)≤1/60)
  have coef : 0≤2+(c.dissipation t)^(1/60:ℝ) := by positivity
  have cmp := Real.rpow_le_rpow coef (add_le_add_right dm 2) (by norm_num : (0:ℝ)≤12/7)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (c.materialSpeedEnvelope_pos tp.le).le _)]
  change ((2+(c.dissipation t)^(1/60:ℝ))*(B t)^(7/12:ℝ))^(12/7:ℝ)≤_
  rw [Real.mul_rpow coef (Real.rpow_nonneg bp _),←Real.rpow_mul bp]
  norm_num
  exact mul_le_mul_of_nonneg_right cmp bp

private theorem memLp_of_power_integrable {a:ℝ} {V:ℝ→ℝ} (ms : ContinuousOn V (Ioi a))
    (pos : ∀t∈Ioi a, 0≤V t) (integ : IntegrableOn (fun t => (V t)^(12/7:ℝ)) (Ioi a)) :
    MemLp V (ENNReal.ofReal (12/7:ℝ)) (volume.restrict (Ioi a)) := by
  apply (integrable_norm_rpow_iff (ms.aestronglyMeasurable measurableSet_Ioi)
    (by norm_num : ENNReal.ofReal (12/7:ℝ)≠0) ENNReal.ofReal_ne_top).mp
  apply integ.congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (pos t ht),ENNReal.toReal_ofReal (by norm_num)]

theorem material_force_speed_tail (flow : c.IsNormalFEF) {a:ℝ} (ha:0<a) :
    ∃V:ℝ→ℝ, ContDiffOn ℝ ∞ V (Ioi 0) ∧
      MemLp V (ENNReal.ofReal (12/7:ℝ)) (volume.restrict (Ioi a)) ∧
      IntegrableOn (fun t => (V t)^(12/7:ℝ)) (Ioi a) ∧
      ∀t≥0, 0≤V t ∧ ∀u:ℝ, |force (c.position t) u|≤V t := by
  have i := c.materialSpeedEnvelope_power_integrableOn flow ha
  exact ⟨c.materialSpeedEnvelope,c.materialSpeedEnvelope_smooth,
    memLp_of_power_integrable (c.materialSpeedEnvelope_smooth.continuousOn.mono (Ioi_subset_Ioi ha.le))
      (fun _ ht => (c.materialSpeedEnvelope_pos (ha.trans ht).le).le) i,i,
    fun _ ht=>⟨(c.materialSpeedEnvelope_pos ht).le,c.material_force_le_speedEnvelope ht⟩⟩

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.material_force_speed_tail
