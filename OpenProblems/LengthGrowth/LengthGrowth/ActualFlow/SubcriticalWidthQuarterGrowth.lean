import LengthGrowth.ActualFlow.WidthAtProductRecords

noncomputable section
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c:ForwardImmersion)

/-- A power below two fifths in energy-normalized strip half-width is sufficient,
with arbitrary multiplicative constant. The width hypothesis is needed only at
positive-time product records above a fixed threshold. -/
theorem quarter_bound_of_subcritical_strip_width (flow:c.IsNormalFEF) {K M α:ℝ}
    (subcritical:α<2/5)
    (thin:∀t:ℝ,0<t → K<c.normalizedProduct t →
      (∀s∈Icc 0 t,c.normalizedProduct s≤c.normalizedProduct t) →
      ∃r:ℝ,0<r ∧ c.FitsPhysicalStrip r t ∧ c.energy t*r≤M*(c.normalizedProduct t)^α) :
    c.HasBoundedEnergyLength ∧ c.HasQuarterLengthBound := by
  let b:ℝ:=1/2^162
  have bp:0<b := by norm_num [b]
  have gap:b<(1:ℝ)/2^161 := by norm_num [b]
  have p:0<2-α*5 := by linarith
  have big:∀ᶠ u:ℝ in atTop,M^5/b≤u^(2-α*5) := (tendsto_atTop.mp (tendsto_rpow_atTop p)) _
  obtain ⟨threshold,large⟩:=eventually_atTop.mp big
  apply c.quarter_bound_of_high_record_strips flow (K:=max K threshold) gap
  intro t ht above rec
  obtain ⟨r,hr,fit,width⟩:=thin t ht ((le_max_left _ _).trans_lt above) rec
  let U:=c.normalizedProduct t
  have up:0<U := mul_pos (c.energy_pos ht.le) (c.length_pos ht.le)
  have enough := large U ((le_max_right _ _).trans above.le)
  have coef:M^5≤b*U^(2-α*5) := by simpa only [mul_comm b] using (div_le_iff₀ bp).mp enough
  have grow:0≤U^(α*5) := (Real.rpow_pos_of_pos up _).le
  have powers:U^(2-α*5)*U^(α*5)=U^2 := by
    rw [←Real.rpow_add up,sub_add_cancel]
    norm_num
  have scaled:(U^α)^5=U^(α*5) := by
    rw [←Real.rpow_natCast (U^α) 5,←Real.rpow_mul up.le]; norm_num
  have applypow:=pow_le_pow_left₀ (mul_nonneg (c.energy_pos ht.le).le hr.le) width 5
  refine ⟨r,hr,fit,?_⟩
  calc (c.energy t*r)^5 ≤ (M*U^α)^5 := applypow
       _ = M^5*U^(α*5) := by rw [mul_pow,scaled]
       _ ≤ (b*U^(2-α*5))*U^(α*5) := mul_le_mul_of_nonneg_right coef grow
       _ = b*U^2 := by rw [mul_assoc,powers]

/-- Uniform strip control at all high-product times in particular controls the
record times, without a continuity or measurability assumption on the chosen strips. -/
theorem quarter_bound_of_high_product_strips (flow:c.IsNormalFEF) {K b:ℝ} (gap:b<(1:ℝ)/2^161)
    (thin:∀t:ℝ,0<t → K<c.normalizedProduct t →
      ∃r:ℝ,0<r ∧ c.FitsPhysicalStrip r t ∧ (c.energy t*r)^5≤b*(c.normalizedProduct t)^2) :
    c.HasBoundedEnergyLength ∧ c.HasQuarterLengthBound :=
  c.quarter_bound_of_high_record_strips flow gap (fun t ht high _=>thin t ht high)

#print axioms quarter_bound_of_subcritical_strip_width
#print axioms quarter_bound_of_high_product_strips
end LengthGrowth.ActualFlow.ForwardImmersion

