import LengthGrowth.ActualFlow.ArcExpand

/-! A chord sensor and its position expansion for merely integrable
curvature. The sensor is continuous even outside the given interval. -/

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

private theorem local_bounds {S : Set ℝ} {x : ℝ} (hx : x ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, Icc a b ∈ 𝓝[S] x := by
  have hl : ∃ a ∈ S, Ici a ∈ 𝓝[S] x := by
    by_cases h : ∃ y ∈ S, y < x
    · obtain ⟨y, hy, hyx⟩ := h
      exact ⟨y, hy, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hyx)⟩
    · exact ⟨x, hx, Filter.mem_of_superset self_mem_nhdsWithin
        (fun y hy => le_of_not_gt fun h' => h ⟨y,hy,h'⟩)⟩
  have hr : ∃ b ∈ S, Iic b ∈ 𝓝[S] x := by
    by_cases h : ∃ y ∈ S, x < y
    · obtain ⟨y, hy, hxy⟩ := h
      exact ⟨y, hy, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hxy)⟩
    · exact ⟨x, hx, Filter.mem_of_superset self_mem_nhdsWithin
        (fun y hy => le_of_not_gt fun h' => h ⟨y,hy,h'⟩)⟩
  obtain ⟨a, ha, hl⟩ := hl
  obtain ⟨b, hb, hr⟩ := hr
  exact ⟨a, ha, b, hb, inter_mem hl hr⟩

/-- The interval integral convention gives zero wherever the interval
is not integrable. Its integrability domain is itself an interval. -/
theorem phase_measurable (R : ℝ) (k : ℝ → ℝ) : Measurable (phase R k) := by
  classical
  let S := {x : ℝ | IntervalIntegrable k volume x R}
  have hr : R ∈ S := IntervalIntegrable.refl
  have hs : OrdConnected S := by
    constructor
    intro x hx y hy z hz
    have hxy := IntervalIntegrable.trans hx (IntervalIntegrable.symm hy)
    have hz' : z ∈ uIcc x y := Icc_subset_uIcc hz
    exact (hxy.mono_set (uIcc_subset_uIcc hz' right_mem_uIcc)).trans hy
  have hc : ContinuousOn (phase R k) S := by
    intro x hx
    obtain ⟨a, ha, b, hb, he⟩ := local_bounds hx
    have ha' : min a R ∈ S := by rcases min_choice a R with h|h <;> simp only [h] <;> assumption
    have hb' : max b R ∈ S := by rcases max_choice b R with h|h <;> simp only [h] <;> assumption
    have hi := IntervalIntegrable.trans ha' (IntervalIntegrable.symm hb')
    have hR : R ∈ uIcc (min a R) (max b R) :=
      Icc_subset_uIcc ⟨min_le_right _ _, le_max_right _ _⟩
    have hcont : ContinuousOn (phase R k) (uIcc (min a R) (max b R)) := by
      have e : phase R k = fun s => -(∫ r in R..s, k r) :=
        funext fun s => intervalIntegral.integral_symm _ _
      rw [e]
      exact (intervalIntegral.continuousOn_primitive_interval' hi hR).neg
    have hm : uIcc (min a R) (max b R) ∈ 𝓝[S] x :=
      Filter.mem_of_superset he fun _ h => Icc_subset_uIcc
        ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
    exact (hcont x (mem_of_mem_nhdsWithin hx hm)).mono_of_mem_nhdsWithin hm
  have hz : S.piecewise (phase R k) (fun _ => 0) = phase R k := by
    funext x
    by_cases hx : x ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hx]
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      exact (intervalIntegral.integral_undef hx).symm
  exact hz ▸ (hc.measurable_piecewise continuousOn_const hs.measurableSet)

theorem weight_cont_global (R : ℝ) (k : ℝ → ℝ) : Continuous (weight R k) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun x => sin (phase R k x)) volume a b := by
    apply (intervalIntegrable_const (a := a) (b := b) (μ := volume) (c := (1:ℝ))).mono_fun
    · exact (Real.continuous_sin.measurable.comp (phase_measurable R k)).aestronglyMeasurable
    · filter_upwards with x
      simpa only [Real.norm_eq_abs, abs_one] using abs_sin_le_one (phase R k x)
  exact (intervalIntegral.continuous_primitive hi 0).neg

theorem weight_circle_integrable {R : ℝ} (hR : 1 ≤ R) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 R) (hflat : ∀ x ∈ Icc (R/2) R, k x = 1)
    {x : ℝ} (hx : x ∈ Icc (R/2) R) :
    weight R k x = weight R k R + 1 - cos (R-x) := by
  have hp : x ∈ uIcc 0 R := Icc_subset_uIcc ⟨by linarith [hx.1], hx.2⟩
  have hi : IntervalIntegrable (fun r => sin (phase R k r)) volume 0 R :=
    (Real.continuous_sin.comp_continuousOn (phase_continuous hk)).intervalIntegrable
  have hi₀ := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hp)
  have hi₁ := hi.mono_set (uIcc_subset_uIcc hp right_mem_uIcc)
  have e := intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁
  have eq : (∫ t in x..R, sin (phase R k t)) = 1 - cos (R-x) := by
    have der (r : ℝ) : HasDerivAt (fun s => cos (R-s)) (sin (R-r)) r := by
      simpa using ((hasDerivAt_id' r).const_sub R).cos
    calc
      _ = ∫ t in x..R, sin (R-t) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hx.2] at hr
        have hl (t : ℝ) (ht : t ∈ uIcc r R) : k t = 1 := by
          rw [uIcc_of_le hr.2] at ht
          exact hflat _ ⟨(hx.1.trans hr.1).trans ht.1, ht.2⟩
        have ep : phase R k r = R-r := by
          rw [phase, intervalIntegral.integral_congr (g := fun _ => 1) hl,
            intervalIntegral.integral_const, smul_eq_mul, mul_one]
        exact congrArg Real.sin ep
      _ = _ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
          ((Real.continuous_sin.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _),
          sub_self, cos_zero]
  rw [eq] at e
  unfold weight
  linarith only [e]

theorem chord_sensor {R B : ℝ} (hR : 1 ≤ R) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 R) (hflat : ∀ x ∈ Icc (R/2) R, k x = 1)
    (hb : ∀ x ∈ Icc 0 R, |∫ r in (0:ℝ)..x, Real.sin (phase R k r)| ≤ B) :
    ∃ C : ℝ, Sensor R B C (weight R k) := by
  refine ⟨weight R k R + 1, weight_cont_global R k, ?_, ?_⟩
  · intro x hx
    rw [weight, abs_neg]
    exact hb x hx
  · exact fun _ hx => weight_circle_integrable hR hk hflat ⟨hx.1, by linarith [hx.2]⟩

theorem variation_integrable {R : ℝ} (hR : 1 ≤ R) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 R) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 R) :
    (∫ x in (0:ℝ)..R, -Real.sin (phase R k x) * phase R f x) =
      ∫ x in (0:ℝ)..R, weight R k x * f x := by
  have hg : IntervalIntegrable (fun x => -Real.sin (phase R k x)) volume 0 R :=
    (Real.continuous_sin.comp_continuousOn (phase_continuous hk)).neg.intervalIntegrable
  simpa only [weight, intervalIntegral.integral_neg] using
    phase_triangle (zero_le_one.trans hR) hf hg

theorem expand_integrable {R : ℝ} (hR : 1 ≤ R) {k : ℝ → ℝ} (hk : IntervalIntegrable k volume 0 R)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 R) :
    position R (k+f) = position R k + (∫ x in (0:ℝ)..R, weight R k x * f x) +
      remainder R k f := by
  have c := phase_continuous hk
  have p := phase_continuous hf
  have h₀ : IntervalIntegrable (fun x => Real.cos (phase R k x)) volume 0 R :=
    (Real.continuous_cos.comp_continuousOn c).intervalIntegrable
  have h₁ : IntervalIntegrable (fun x => -Real.sin (phase R k x) * phase R f x) volume 0 R :=
    ((Real.continuous_sin.comp_continuousOn c).neg.mul p).intervalIntegrable
  have h₂ : IntervalIntegrable (fun x => cosError (phase R k x) (phase R f x)) volume 0 R :=
    (cosError_cont c p).intervalIntegrable
  rw [position, position, remainder, ← variation_integrable hR hk hf,
    ← intervalIntegral.integral_add h₀ h₁, ← intervalIntegral.integral_add (h₀.add h₁) h₂]
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [phase_add_integrable hk hf hx, cosError]
  ring

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.weight_cont_global
#print axioms LengthGrowth.RotatingFront.Rows.Join.chord_sensor
#print axioms LengthGrowth.RotatingFront.Rows.Join.expand_integrable

