import LengthGrowth.ActualFlow.StripMaterialTurns
import LengthGrowth.ActualFlow.MacroscopicTurningRecords

noncomputable section
open Set Complex MeasureTheory
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

/-- The sum is over disjoint material arcs with separate directions, centers,
and half-widths. A gap can be a zero-count part of the partition. -/
def HasLocalTurnCharge (t Q : ℝ) : Prop :=
  ∃(N:ℕ) (p r h:ℕ→ℝ) (z:ℕ→ℂ) (n:ℕ→ℕ), Monotone p ∧ 0≤p 0 ∧ p N≤c.period ∧
  (∀i<N,0<r i ∧ ‖z i‖=1 ∧
    (∀u∈Icc (p i) (p (i+1)),|(z i*c.position t u).im-h i|≤r i) ∧
    n i*(2*Real.pi)≤|∫u in p i..p (i+1),curvature (c.position t) u*speed (c.position t) u|) ∧
  Q=∑i∈Finset.range N,(n i:ℝ)/(r i)^5

theorem dissipation_bounds_local_turn_charge {t Q : ℝ} (ht : 0≤t) (charge : c.HasLocalTurnCharge t Q) :
    Q≤2^160*c.dissipation t := by
  obtain ⟨N,p,r,h,z,n,mono,p0,pN,ev,rfl⟩:=charge
  let f:=fun u=>force (c.position t) u^2*speed (c.position t) u
  have cf : Continuous f := ((force_smooth (c.position_slice_smooth ht) (c.immersion t ht)).continuous.pow 2).mul
    (speed_smooth (c.position_slice_smooth ht) (c.immersion t ht)).continuous
  have single i (iN : i<N) : (n i:ℝ)/(r i)^5≤2^160*(∫u in p i..p (i+1),f u) := by
    obtain ⟨hr,uz,fit,turn⟩:=ev i iN
    have cost:=c.material_turn_count_strip_cost (mono (Nat.le_succ i)) ht hr uz fit (n i) turn
    change (n i:ℝ)*(1/2^160)≤r i^5*(∫u in p i..p (i+1),f u) at cost
    apply (div_le_iff₀ (pow_pos hr 5)).mpr
    linarith only [cost]
  have accum (m:ℕ) (hm:m≤N) : ∑i∈Finset.range m,(n i:ℝ)/(r i)^5 ≤ 2^160*(∫u in p 0..p m,f u) := by
    induction m with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have early:=ih ((Nat.le_succ j).trans hm)
      have paid:=single j ((Nat.lt_succ_self j).trans_le hm)
      have sums:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
        (cf.intervalIntegrable (p 0) (p j)) (cf.intervalIntegrable (p j) (p (j+1)))
      linarith only [early,paid,sums]
  have all:=intervalIntegral.integral_mono_interval (μ:=volume) p0 (mono (Nat.zero_le N)) pN
    (Filter.Eventually.of_forall (fun u=>mul_nonneg (sq_nonneg (force (c.position t) u))
      (norm_nonneg (deriv (c.position t) u)))) (cf.intervalIntegrable 0 c.period)
  change (∫u in p 0..p N,f u)≤c.dissipation t at all
  exact (accum N le_rfl).trans (mul_le_mul_of_nonneg_left all (by norm_num))

theorem local_turn_charge_at_product_record (flow : c.IsNormalFEF) {t Q : ℝ} (ht : 0<t)
    (record : ∀s∈Icc 0 t,c.normalizedProduct s≤c.normalizedProduct t)
    (charge : c.HasLocalTurnCharge t Q) :
    Q*c.normalizedProduct t^2≤2^161*c.energy t^5 := by
  have cost:=c.dissipation_bounds_local_turn_charge ht.le charge
  have hd:=c.dissipation_at_product_record flow ht record
  have ep:=c.energy_pos ht.le
  field_simp [ep.ne'] at hd
  have a:=mul_le_mul_of_nonneg_right cost (mul_nonneg (sq_nonneg (c.energy t)) (sq_nonneg (c.length t)))
  have b:=mul_le_mul_of_nonneg_right hd (sq_nonneg (c.energy t))
  dsimp only [normalizedProduct]
  nlinarith only [a,b]

/-- A local criterion for fourth-root growth. It imposes no global strip at
high records: the material arcs providing the charge may occupy different strips. -/
theorem quarter_bound_of_local_turn_charges (flow : c.IsNormalFEF) {K : ℝ}
    (folded : ∀t:ℝ,0<t → K<c.normalizedProduct t →
      (∀s∈Icc 0 t,c.normalizedProduct s≤c.normalizedProduct t) →
      ∃Q:ℝ,c.HasLocalTurnCharge t Q ∧ 2^161*c.energy t^5<Q*c.normalizedProduct t^2) :
    c.HasBoundedEnergyLength ∧ c.HasQuarterLengthBound := by
  have bound : c.HasBoundedEnergyLength := by
    refine ⟨max (c.normalizedProduct 0) K,?_⟩
    intro t ht
    by_contra! above
    have cont:=c.normalizedProduct_continuousOn.mono (show Icc 0 t⊆Ici 0 from fun _ h=>h.1)
    obtain ⟨v,vI,big⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) cont
    have high:=above.trans_le (big (right_mem_Icc.mpr ht))
    have vp:0<v := lt_of_le_of_ne vI.1 (by
      intro eq
      exact (lt_irrefl _) ((le_max_left _ _).trans_lt (eq ▸ high)))
    have record : ∀s∈Icc 0 v,c.normalizedProduct s≤c.normalizedProduct v :=
      fun s hs=>big ⟨hs.1,hs.2.trans vI.2⟩
    obtain ⟨Q,charge,hQ⟩:=folded v vp ((le_max_right _ _).trans_lt high) record
    exact (not_lt_of_ge (c.local_turn_charge_at_product_record flow vp record charge)) hQ
  exact ⟨bound,(c.quarter_length_iff_bounded_energyLength flow).mpr bound⟩

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.dissipation_bounds_local_turn_charge
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.local_turn_charge_at_product_record
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_bound_of_local_turn_charges
