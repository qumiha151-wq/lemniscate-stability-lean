import SolitonClassification.Limits.MassEquality

/-! # The normalized product and its rigidity at equality -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def Profile.weight (p : Profile) := p.bending*p.c.period/p.A^4

theorem Profile.weight_eq (p : Profile) : p.weight=p.energy*p.length := by
  rw [weight,energy,length]
  ring

theorem minLength_pos : 0<minLength := by
  have := half_pos
  have := D_pos
  unfold minLength
  positivity

theorem product_value : minEnergy*minLength=8*(1+γ) := by
  rw [minEnergy,minLength_eq]
  have j := γ_pos
  field_simp
  linear_combination 8*(γ+1)*D_sq

theorem lower_product {b : ℝ} (hb : b<8*(1+γ)) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → b<p.weight := by
  rw [←product_value] at hb
  obtain ⟨l,i,h⟩ := exists_between (show max (b/minEnergy) 0<minLength from
    max_lt ((div_lt_iff₀ minEnergy_pos).mpr (by rw [mul_comm];exact hb)) minLength_pos)
  obtain ⟨k,j⟩ := max_lt_iff.mp i
  obtain ⟨r,g⟩ := lower_length h
  obtain ⟨s,u⟩ := lower_energy ((div_lt_iff₀ j).mpr
    (show b<minEnergy*l by rw [mul_comm];exact (div_lt_iff₀ minEnergy_pos).mp k))
  refine ⟨max r s,fun p e => ?_⟩
  have t := (div_lt_iff₀ j).mp (u p ((le_max_right ..).trans e))
  rw [p.weight_eq]
  exact t.trans_le (mul_le_mul_of_nonneg_left (g p ((le_max_left ..).trans e)).le p.energy_nn)

theorem minimal_length_iff {p : ℕ → Profile} (h : Tendsto (fun n => (p n).H) atTop atTop) :
    Tendsto (fun n => (p n).length) atTop (𝓝 minLength) ↔
      Tendsto (fun n => (p n).weight) atTop (𝓝 (8*(1+γ))) := by
  rw [←product_value]
  constructor
  · intro l
    exact ((shortest_energy h l).mul l).congr fun n => (p n).weight_eq.symm
  intro j
  rw [tendsto_order]
  constructor
  · intro b g
    obtain ⟨R,k⟩ := lower_length g
    exact (h.eventually (eventually_ge_atTop R)).mono fun n r => k (p n) r
  intro b g
  have i := minLength_pos.trans g
  have q := mul_lt_mul_of_pos_left g minEnergy_pos
  obtain ⟨d,m,w⟩ := exists_between ((div_lt_iff₀ i).mpr q)
  obtain ⟨R,k⟩ := lower_energy w
  filter_upwards [j.eventually_lt_const ((div_lt_iff₀ i).mp m),
    h.eventually (eventually_ge_atTop R)] with n u v
  rw [(p n).weight_eq] at u
  by_contra! l
  exact u.not_ge ((mul_le_mul_of_nonneg_right (k _ v).le i.le).trans
    (mul_le_mul_of_nonneg_left l (p n).energy_nn))

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.product_value
#print axioms ClosedSimilarity.Limits.lower_product
#print axioms ClosedSimilarity.Limits.minimal_length_iff
