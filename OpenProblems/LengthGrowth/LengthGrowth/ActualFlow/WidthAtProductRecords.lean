import LengthGrowth.ActualFlow.FifthRootWidthFlow
import LengthGrowth.ActualFlow.MacroscopicTurningRecords

noncomputable section
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c:ForwardImmersion)

private theorem width_of_low_dissipation {t r:ℝ} (ht:0≤t) (hr:0<r) (fit:c.FitsPhysicalStrip r t)
    (low:c.dissipation t*c.length t^2≤2*c.energy t^3) :
    (1:ℝ)/2^161*(c.normalizedProduct t)^2 ≤ (c.energy t*r)^5 := by
  have static:=c.strip_width_fifth_dissipation ht hr fit
  have h₁:=mul_le_mul_of_nonneg_right static (mul_nonneg (sq_nonneg (c.energy t)) (sq_nonneg (c.length t)))
  have h₂:=mul_le_mul_of_nonneg_right low (mul_nonneg (pow_nonneg hr.le 5) (sq_nonneg (c.energy t)))
  dsimp only [normalizedProduct]
  nlinarith only [h₁,h₂]

/-- At every positive time of nonnegative product derivative, every strip
containing the actual curve obeys the critical normalized width lower bound. -/
theorem width_at_nonnegative_product_derivative (flow:c.IsNormalFEF) {t r:ℝ} (ht:0<t)
    (slope:0≤deriv c.normalizedProduct t) (hr:0<r) (fit:c.FitsPhysicalStrip r t) :
    (1:ℝ)/2^161*(c.normalizedProduct t)^2 ≤ (c.energy t*r)^5 := by
  rw [(c.normalizedProduct_hasDerivAt_normal flow ht).deriv] at slope
  apply c.width_of_low_dissipation ht.le hr fit
  have dn:=c.dissipation_nonneg t
  have lp:=c.length_pos ht.le
  have ep:=c.energy_pos ht.le
  rcases eq_or_lt_of_le dn with hz|dp
  · rw [←hz,zero_mul]
    positivity
  · have sq:=pow_le_pow_left₀ (mul_nonneg lp.le dn) (sub_nonneg.mp slope) 2
    apply (mul_le_mul_iff_left₀ dp).mp
    nlinarith only [sq,mul_le_mul_of_nonneg_left (c.lengthRate_sq_le ht.le) (sq_nonneg (c.energy t))]

theorem width_at_product_record (flow:c.IsNormalFEF) {t r:ℝ} (ht:0<t)
    (rec:∀s∈Icc 0 t,c.normalizedProduct s≤c.normalizedProduct t)
    (hr:0<r) (fit:c.FitsPhysicalStrip r t) :
    (1:ℝ)/2^161*(c.normalizedProduct t)^2 ≤ (c.energy t*r)^5 := by
  have hd:=c.dissipation_at_product_record flow ht rec
  have ep:=c.energy_pos ht.le
  field_simp [ep.ne'] at hd
  apply c.width_of_low_dissipation ht.le hr fit
  nlinarith only [hd]

/-- A strict gap at high positive-time records bounds the energy-length product
explicitly on every slice, including times at which the product is decreasing. -/
theorem product_cap_of_record_strips (flow:c.IsNormalFEF) {K b:ℝ} (gap:b<(1:ℝ)/2^161)
    (thin:∀t:ℝ,0<t → K<c.normalizedProduct t →
      (∀s∈Icc 0 t,c.normalizedProduct s≤c.normalizedProduct t) →
      ∃r:ℝ,0<r ∧ c.FitsPhysicalStrip r t ∧ (c.energy t*r)^5≤b*(c.normalizedProduct t)^2) :
    ∀t:ℝ,0≤t → c.normalizedProduct t≤max (c.normalizedProduct 0) K := by
  intro t ht
  by_contra! gt
  have cont:=c.normalizedProduct_continuousOn.mono (show Icc 0 t⊆Ici 0 from fun _ h=>h.1)
  obtain ⟨v,hv,big⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) cont
  have higher:=gt.trans_le (big (right_mem_Icc.mpr ht))
  have vp:0<v := lt_of_le_of_ne hv.1 (by
    intro eq
    exact (lt_irrefl _ ) ((le_max_left _ _).trans_lt (eq ▸ higher)))
  have record:∀s∈Icc 0 v,c.normalizedProduct s≤c.normalizedProduct v :=
    fun s hs=>big ⟨hs.1,hs.2.trans hv.2⟩
  obtain ⟨r,hr,fit,small⟩:=thin v vp ((le_max_right _ _).trans_lt higher) record
  have lower:=c.width_at_product_record flow vp record hr fit
  have prod:0<c.normalizedProduct v := mul_pos (c.energy_pos vp.le) (c.length_pos vp.le)
  exact (not_lt_of_ge (lower.trans small)) (mul_lt_mul_of_pos_right gap (sq_pos_of_pos prod))

theorem quarter_bound_of_high_record_strips (flow:c.IsNormalFEF) {K b:ℝ} (gap:b<(1:ℝ)/2^161)
    (thin:∀t:ℝ,0<t → K<c.normalizedProduct t →
      (∀s∈Icc 0 t,c.normalizedProduct s≤c.normalizedProduct t) →
      ∃r:ℝ,0<r ∧ c.FitsPhysicalStrip r t ∧ (c.energy t*r)^5≤b*(c.normalizedProduct t)^2) :
    c.HasBoundedEnergyLength ∧ c.HasQuarterLengthBound := by
  have bounded:c.HasBoundedEnergyLength := ⟨_,c.product_cap_of_record_strips flow gap thin⟩
  exact ⟨bounded,(c.quarter_length_iff_bounded_energyLength flow).mpr bounded⟩

#print axioms width_at_nonnegative_product_derivative
#print axioms quarter_bound_of_high_record_strips
end LengthGrowth.ActualFlow.ForwardImmersion

