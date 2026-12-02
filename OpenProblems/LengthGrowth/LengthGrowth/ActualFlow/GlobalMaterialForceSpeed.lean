import LengthGrowth.ActualFlow.MaterialForceSpeedTail
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Set MeasureTheory Function
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

/-- A smooth majorant for the speed of all material points, including the
initial slice, with finite 12/7 power integral over the whole forward time axis. -/
theorem global_material_force_speed (flow : c.IsNormalFEF) :
    ∃ V : ℝ→ℝ, ContDiff ℝ ∞ V ∧
      MemLp V (ENNReal.ofReal (12/7:ℝ)) (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun t => (V t)^(12/7:ℝ)) (Ioi 0) ∧
      ∀t≥0, 0≤V t ∧ ∀u:ℝ, |force (c.position t) u|≤V t := by
  let rect := Icc (0:ℝ) 2 ×ˢ Icc 0 c.period
  have compact : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have cf := c.force_continuousOn.abs.mono
    (show rect⊆Ici 0 ×ˢ (univ:Set ℝ) from fun _ h => ⟨h.1.1,mem_univ _⟩)
  obtain ⟨M,bd⟩ := compact.bddAbove_image cf
  have early (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (u : ℝ) : |force (c.position t) u|≤M := by
    let p := c.regularPositionAt ht.1
    have per : Periodic (force (c.position t)) c.period := force_periodic p.smooth p.regular p.periodic
    have wrap := per.sub_zsmul_eq (x:=u) (toIcoDiv c.period_pos 0 u)
    rw [self_sub_toIcoDiv_zsmul] at wrap
    rw [←wrap]
    exact bd ⟨(t,toIcoMod c.period_pos 0 u),
      ⟨ht,Ico_subset_Icc_self (toIcoMod_mem_Ico' c.period_pos u)⟩,rfl⟩
  let q := fun t:ℝ => Real.smoothTransition (t-1)
  let V := fun t:ℝ => (1-q t)*M+q t*c.materialSpeedEnvelope t
  have sq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have small (t:ℝ) (ht:t≤1) : V t=M := by
    simp [V,q,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]
  have large (t:ℝ) (ht:2≤t) : V t=c.materialSpeedEnvelope t := by
    simp [V,q,Real.smoothTransition.one_of_one_le (by linarith : 1≤t-1)]
  have sv : ContDiff ℝ ∞ V := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases tp : 0<t
    · have localSmooth : ContDiffOn ℝ ∞ V (Ioi 0) :=
        (((contDiffOn_const.sub sq.contDiffOn).mul contDiffOn_const).add
          (sq.contDiffOn.mul c.materialSpeedEnvelope_smooth))
      exact localSmooth.contDiffAt (isOpen_Ioi.mem_nhds tp)
    · apply (contDiffAt_const (c:=M)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (by linarith : t<1)] with x hx
      exact small x hx.le
  have bounds (t:ℝ) (ht:0≤t) (u:ℝ) : |force (c.position t) u|≤V t := by
    by_cases late : 2≤t
    · rw [large t late]
      exact c.material_force_le_speedEnvelope ht u
    · have q₀ : 0≤q t := Real.smoothTransition.nonneg _
      have q₁ : q t≤1 := Real.smoothTransition.le_one _
      have lo := mul_le_mul_of_nonneg_left (early t ⟨ht,(le_of_not_ge late)⟩ u) (sub_nonneg.mpr q₁)
      have hi := mul_le_mul_of_nonneg_left (c.material_force_le_speedEnvelope ht u) q₀
      dsimp only [V]
      linarith only [lo,hi]
  have nn (t:ℝ) (ht:0≤t) : 0≤V t := (abs_nonneg _).trans (bounds t ht 0)
  have powerCont : Continuous (fun t => (V t)^(12/7:ℝ)) :=
    sv.continuous.rpow_const (fun _ => Or.inr (by norm_num))
  have tail : IntegrableOn (fun t => (V t)^(12/7:ℝ)) (Ioi 2) := by
    apply (c.materialSpeedEnvelope_power_integrableOn flow (by norm_num : (0:ℝ)<2)).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [large t ht.le]
  have first : IntegrableOn (fun t => (V t)^(12/7:ℝ)) (Icc 0 2) :=
    powerCont.continuousOn.integrableOn_Icc
  have integ : IntegrableOn (fun t => (V t)^(12/7:ℝ)) (Ioi 0) := by
    apply (first.union tail).mono_set
    intro t ht
    by_cases h:t≤2
    · exact Or.inl ⟨ht.le,h⟩
    · exact Or.inr (lt_of_not_ge h)
  refine ⟨V,sv,?_,integ,fun t ht=>⟨nn t ht,bounds t ht⟩⟩
  apply (integrable_norm_rpow_iff sv.continuous.aestronglyMeasurable
    (by norm_num : ENNReal.ofReal (12/7:ℝ)≠0) ENNReal.ofReal_ne_top).mp
  apply integ.congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (nn t ht.le),ENNReal.toReal_ofReal (by norm_num)]

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.global_material_force_speed
