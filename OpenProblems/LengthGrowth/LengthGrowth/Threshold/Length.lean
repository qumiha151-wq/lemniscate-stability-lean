import LengthGrowth.Threshold.Balance

/-! # Decay and the exact length coefficient -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

theorem lower_line (hf : c.IsNormalFEF) {s t M : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hM : ∀ x ∈ Ioo s t, U c x ≤ M) :
    lower c s + (8*Real.pi^2/M^3)*(t-s) ≤ lower c t := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (lower c) (deriv (lower c))
    hst ((lower_continuous c).mono (fun _ h => hs.trans h.1))
    (fun _ h => (lower_deriv c hf (hs.trans_lt h.1)).differentiableAt.hasDerivAt)
  have hp := hs.trans_lt hx.1
  have hu := U_pos c hp.le
  have h : 8*Real.pi^2/M^3 ≤ deriv (lower c) x :=
    le_trans (by gcongr; exact hM x hx) (lower_rate c hf hp)
  rw [he,le_div_iff₀ (sub_pos.mpr hst)] at h
  linarith only [h]

theorem comparison {t : ℝ} (ht : 0 ≤ t) :
    (4*Real.pi^2)^8 * lower c t ≤ upper c t := by
  have hu := U_pos c ht
  have h : (4*Real.pi^2)^8 ≤ U c t ^ 8 :=
    pow_le_pow_left₀ (by positivity) (U_floor c ht) _
  have hl : 0 ≤ lower c t := by unfold lower; positivity
  apply (mul_le_mul_of_nonneg_right h hl).trans
  unfold lower upper
  apply le_of_eq
  field_simp

theorem grow (hf : c.IsNormalFEF) {s M : ℝ} (hs : 0 ≤ s) (hm : 0 < M)
    (hM : ∀ t, s < t → U c t ≤ M) : Tendsto (upper c) atTop atTop := by
  let v := fun t => lower c s + (8*Real.pi^2/M^3)*(t-s)
  have hk : 0 < 8*Real.pi^2/M^3 := by positivity
  have ht : Tendsto (fun t : ℝ => t-s) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
  have hv : Tendsto v atTop atTop := tendsto_atTop_add_const_left atTop _
    (ht.const_mul_atTop hk)
  apply tendsto_atTop_mono' atTop _
    (hv.const_mul_atTop (show 0 < (4*Real.pi^2)^8 by positivity))
  filter_upwards [eventually_gt_atTop s] with t ht
  exact le_trans (mul_le_mul_of_nonneg_left
    (lower_line c hf hs ht (fun x hx => hM x hx.1)) (by positivity))
    (comparison c (hs.trans ht.le))

theorem decay (hf : c.IsNormalFEF) {s : ℝ} (hs : 0 ≤ s)
    (hp : ∀ t, s < t → Pinched c t) :
    Tendsto (deficit c) atTop (𝓝 0) := by
  have ha (t : ℝ) (ht : s < t) := decay_on c hf hs ht.le (fun x hx => hp x hx.1)
  have hg := grow c hf hs (U_pos c hs) (fun t ht => (ha t ht).1)
  have hw : Tendsto (fun t => (upper c t)^(gap/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [gap] : 0 < gap/4)).comp hg
  have hm : Tendsto (fun t => weighted c s / (upper c t)^(gap/4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hw
  apply squeeze_zero' _ _ hm
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact deficit_nonneg c hf ht
  · filter_upwards [eventually_gt_atTop s] with t ht
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (upper_pos c (hs.trans ht.le)) _)).mpr
      (ha t ht).2

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open Filter Topology

/-- A one-sided comparison for the slope from the origin. Both the
derivative bound and the test level can vary with time. -/
theorem slope_lower {f g h : ℝ → ℝ} {a b : ℝ}
    (cf : ContinuousOn f (Ici 0))
    (df : ∀ t, 0 < t → HasDerivAt f (deriv f t) t)
    (bound : ∀ t, 0 < t → h t ≤ deriv f t)
    (tg : Tendsto g atTop (𝓝 a)) (th : Tendsto h atTop (𝓝 b)) (hab : a < b) :
    ∀ᶠ t in atTop, g t < f t/t := by
  obtain ⟨d,had,hdb⟩ := exists_between hab
  obtain ⟨s,hs⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0:ℝ)).and (th.eventually_const_lt hdb))
  have hs0 := (hs s le_rfl).1
  have tend : Tendsto (fun x => d + (f s-d*s)/x) atTop (𝓝 d) := by
    simpa only [add_zero] using (tendsto_const_nhds.div_atTop
      (a := f s-d*s) (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)).const_add d
  filter_upwards [eventually_gt_atTop s,tg.eventually_lt tend had] with t ht hh
  apply lt_of_lt_of_le hh
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht
    (cf.mono (fun _ h => hs0.le.trans h.1)) (fun u hu => df u (hs0.trans hu.1))
  have hg := (hs x hx.1.le).2.trans_le (bound x (hs0.trans hx.1))
  rw [he,lt_div_iff₀ (sub_pos.mpr ht)] at hg
  have hp := hs0.trans ht
  field_simp
  linarith only [hg]

theorem slope_upper {f g h : ℝ → ℝ} {a b : ℝ}
    (cf : ContinuousOn f (Ici 0))
    (df : ∀ t, 0 < t → HasDerivAt f (deriv f t) t)
    (bound : ∀ t, 0 < t → deriv f t ≤ h t)
    (tg : Tendsto g atTop (𝓝 a)) (th : Tendsto h atTop (𝓝 b)) (hab : b < a) :
    ∀ᶠ t in atTop, f t/t < g t := by
  have hh := slope_lower (f := -f) cf.neg
    (fun t ht => by rw [deriv.neg]; exact (df t ht).neg)
    (fun t ht => by rw [deriv.neg];exact neg_le_neg (bound t ht))
    tg.neg th.neg (neg_lt_neg hab)
  simpa only [Pi.neg_apply, neg_div,neg_lt_neg_iff] using hh

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

theorem turn_floor (hu : Tendsto (U c) atTop (𝓝 (K c ^ 2))) :
    4*Real.pi^2 ≤ K c^2 :=
  ge_of_tendsto hu ((eventually_ge_atTop (0 : ℝ)).mono (fun _ ht => U_floor c ht))

theorem turn_ne (hu : Tendsto (U c) atTop (𝓝 (K c ^ 2))) : K c ≠ 0 := by
  intro he
  have h := turn_floor c hu
  rw [he] at h
  nlinarith only [h,Real.pi_pos]

/-- The limit of the product alone determines the asymptotic length
at every winding. Pinching is not a premise of this implication. -/
theorem limit_of_product (hf : c.IsNormalFEF)
    (hu : Tendsto (U c) atTop (𝓝 (K c ^ 2))) :
    Tendsto (fun t => c.length t ^ 4 / t) atTop (𝓝 (2*K c ^ 4)) := by
  have hn := turn_ne c hu
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hg : Tendsto (fun t => a/(U c t)^4) atTop (𝓝 (a/(K c^2)^4)) :=
      tendsto_const_nhds.div (hu.pow 4) (by positivity)
    have hh : Tendsto (fun t => 2*K c^6/(U c t)^5) atTop (𝓝 (2*K c^6/(K c^2)^5)) :=
      tendsto_const_nhds.div (hu.pow 5) (by positivity)
    have h := slope_lower (lower_continuous c)
      (fun _ ht => (lower_deriv c hf ht).differentiableAt.hasDerivAt)
      (fun _ ht => lower_turn c hf hn ht) hg hh (by
        apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
        linarith only [mul_lt_mul_of_pos_right ha (show 0 < (K c)^10 by positivity)])
    filter_upwards [h,eventually_gt_atTop 0] with t ht hp
    have hv := U_pos c hp.le
    unfold lower at ht
    field_simp at ht ⊢
    exact ht
  · intro a ha
    have hg : Tendsto (fun t => a*(U c t)^4) atTop (𝓝 (a*(K c^2)^4)) :=
      (hu.pow 4).const_mul a
    have hh : Tendsto (fun t => 2*(U c t)^6) atTop (𝓝 (2*(K c^2)^6)) :=
      (hu.pow 6).const_mul 2
    have h := slope_upper (upper_continuous c)
      (fun _ ht => (upper_rate c hf ht).1)
      (fun _ ht => (upper_rate c hf ht).2) hg hh (by
        linarith only [mul_lt_mul_of_pos_right ha (show 0 < (K c)^8 by positivity)])
    filter_upwards [h,eventually_gt_atTop 0] with t ht hp
    have hv := U_pos c hp.le
    unfold upper at ht
    field_simp at ht ⊢
    exact ht

theorem product_limit (hf : c.IsNormalFEF) {s : ℝ} (hs : 0 ≤ s)
    (hp : ∀ t, s < t → Pinched c t) :
    Tendsto (U c) atTop (𝓝 (K c ^ 2)) := by
  have h := (decay c hf hs hp).add_const (K c^2)
  simpa only [deficit,sub_add_cancel,zero_add] using h

end Dynamics

end LengthGrowth.Threshold

#print axioms LengthGrowth.Threshold.Dynamics.decay
#print axioms LengthGrowth.Threshold.slope_lower
#print axioms LengthGrowth.Threshold.slope_upper
#print axioms LengthGrowth.Threshold.Dynamics.limit_of_product
#print axioms LengthGrowth.Threshold.Dynamics.product_limit
