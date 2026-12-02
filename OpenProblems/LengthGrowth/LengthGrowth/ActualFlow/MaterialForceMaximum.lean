import LengthGrowth.ActualFlow.GlobalMaterialForceSpeed

noncomputable section
open Set MeasureTheory Function
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

/-- Maximum absolute normal speed over one material period. -/
def materialForceMaximum (t:ℝ) : ℝ :=
  sSup ((fun u => |force (c.position t) u|) '' Icc 0 c.period)

theorem materialForceMaximum_continuousOn : ContinuousOn c.materialForceMaximum (Ici 0) := by
  have joint : Continuous (fun z : ℝ×ℝ => |force (c.position (max z.1 0)) z.2|) :=
    c.force_continuousOn.abs.comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd) (fun z => ⟨le_max_right z.1 0,mem_univ _⟩)
  have sup := isCompact_Icc.continuous_sSup (K:=Icc 0 c.period)
    (f:=fun t u => |force (c.position (max t 0)) u|) joint
  exact sup.continuousOn.congr (fun t ht => by
    simp only [materialForceMaximum,max_eq_left (show 0≤t from ht)])

theorem material_force_le_maximum {t:ℝ} (ht:0≤t) (u:ℝ) :
    |force (c.position t) u|≤c.materialForceMaximum t := by
  let p := c.regularPositionAt ht
  have per : Periodic (force (c.position t)) c.period := force_periodic p.smooth p.regular p.periodic
  have wrap := per.sub_zsmul_eq (x:=u) (toIcoDiv c.period_pos 0 u)
  rw [self_sub_toIcoDiv_zsmul] at wrap
  apply le_csSup (s:=((fun v=>|force (c.position t) v|) '' Icc 0 c.period))
  · exact ⟨c.materialSpeedEnvelope t,forall_mem_image.mpr fun v _ => c.material_force_le_speedEnvelope ht v⟩
  · exact ⟨_,Ico_subset_Icc_self (toIcoMod_mem_Ico' c.period_pos u),congrArg abs wrap⟩

/-- The actual spatial maximum of the absolute material speed has integrable
12/7 power on the whole forward time axis. -/
theorem materialForceMaximum_twelve_sevenths (flow : c.IsNormalFEF) :
    MemLp c.materialForceMaximum (ENNReal.ofReal (12/7:ℝ)) (volume.restrict (Ioi 0)) ∧
    IntegrableOn (fun t => (c.materialForceMaximum t)^(12/7:ℝ)) (Ioi 0) := by
  obtain ⟨V,_,lv,_,bd⟩ := c.global_material_force_speed flow
  have measurable := (c.materialForceMaximum_continuousOn.mono Ioi_subset_Ici_self).aestronglyMeasurable
    (μ:=volume) measurableSet_Ioi
  have nn (t:ℝ) (ht:0≤t) : 0≤c.materialForceMaximum t := (abs_nonneg _).trans (c.material_force_le_maximum ht 0)
  have lp : MemLp c.materialForceMaximum (ENNReal.ofReal (12/7:ℝ)) (volume.restrict (Ioi 0)) := by
    apply lv.mono' measurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (nn t ht.le)]
    apply csSup_le ((nonempty_Icc.mpr c.period_pos.le).image _)
    exact forall_mem_image.mpr fun u _ => (bd t ht.le).2 u
  refine ⟨lp,?_⟩
  apply (lp.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top).congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (nn t ht.le),ENNReal.toReal_ofReal (by norm_num)]

theorem material_velocity_le_maximum (flow : c.IsNormalFEF) {t:ℝ} (ht:0<t) (u:ℝ) :
    ‖deriv (fun x => c.position x u) t‖≤c.materialForceMaximum t := by
  rw [(flow t ht u).deriv,norm_mul,norm_neg,normal_unit (c.immersion t ht.le),mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact c.material_force_le_maximum ht.le u

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.materialForceMaximum_twelve_sevenths
