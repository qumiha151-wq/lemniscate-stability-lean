import LengthGrowth.ActualFlow.RadialPathBudget
import LengthGrowth.ActualFlow.RadialWienerRadius

noncomputable section
open MeasureTheory Filter Topology Set
open scoped Interval
namespace LengthGrowth.RadialWiener

/-- An integral estimate valid only prior to a possible exit propagates the
strict initial bound and forces decay. Its hypotheses concern the interior
of each interval, allowing a first hit without assuming control there. -/
theorem initial_budget_decay {M : ℝ → ℝ} {ε : ℝ} (cm : ContinuousOn M (Ici 0))
    (pos : ∀ t, 0 ≤ t → 0 ≤ M t) (initial : M 0 < ε)
    (budget : ∀ a b, 0 ≤ a → a ≤ b → (∀ x ∈ Ioo a b, M x < ε) →
      M b + (∫ t in a..b, M t)/512 ≤ M a) :
    (∀ t, 0 ≤ t → M t < ε) ∧ (∀ t, 0 < t → M t ≤ 512*M 0/t) ∧ Tendsto M atTop (𝓝 0) := by
  let f := fun x : ℝ => M (max x 0)
  have cf : Continuous f := cm.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right x 0)
  have stay (t : ℝ) (ht : 0 ≤ t) : M t < ε := by
    by_contra! reached
    let K := Icc 0 t ∩ f ⁻¹' Ici ε
    have compact : IsCompact K := isCompact_Icc.inter_right (isClosed_Ici.preimage cf)
    have tK : t ∈ K := ⟨⟨ht,le_rfl⟩,by simpa [f,max_eq_left ht] using reached⟩
    obtain ⟨v,hv⟩ := compact.exists_isLeast ⟨t,tK⟩
    have v0 := hv.1.1.1
    have small (x) (hx : x ∈ Ioo 0 v) : M x < ε := by
      by_contra! high
      have xK : x ∈ K := ⟨⟨hx.1.le,hx.2.le.trans hv.1.1.2⟩,by simpa [f,max_eq_left hx.1.le] using high⟩
      exact hx.2.not_ge (hv.2 xK)
    have high : ε ≤ M v := by simpa [f,max_eq_left v0,mem_preimage,mem_Ici] using hv.1.2
    have h := budget 0 v le_rfl v0 small
    have h' := intervalIntegral.integral_nonneg (μ:=volume) (f:=M) v0 (fun x hx => pos x hx.1)
    linarith
  have anti (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : M b ≤ M a := by
    have h := budget a b ha hab (fun x hx => stay x (ha.trans hx.1.le))
    have h' := intervalIntegral.integral_nonneg (μ:=volume) (f:=M) hab (fun x hx => pos x (ha.trans hx.1))
    linarith
  have rate (t : ℝ) (ht : 0 < t) : M t ≤ 512*M 0/t := by
    have bound := budget 0 t le_rfl ht.le (fun x hx => stay x hx.1.le)
    have cI : ContinuousOn M (Icc 0 t) := cm.mono (fun x hx => hx.1)
    have lo := intervalIntegral.integral_mono_on (μ:=volume) ht.le
      (intervalIntegrable_const (c:=M t)) (cI.intervalIntegrable_of_Icc ht.le)
      (fun x hx => anti x t hx.1 hx.2)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at lo
    apply (le_div_iff₀ ht).mpr
    linarith [pos t ht.le]
  refine ⟨stay,rate,?_⟩
  have tail : Tendsto (fun t : ℝ => (512*M 0)*t⁻¹) atTop (𝓝 0) :=
    by simpa using tendsto_inv_atTop_zero.const_mul (512*M 0)
  apply squeeze_zero' _ _ tail
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using pos t ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (by simpa [div_eq_mul_inv] using rate t ht)

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.initial_budget_decay
