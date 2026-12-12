import LengthGrowth.ActualFlow.CorrectorJoint
import LengthGrowth.ActualFlow.JoinStrong

/-! Lifting the weighted cost of a real corrector to the ambient forcing space. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

private theorem spatial_majorant {f : ℝ → ℝ → ℂ} {z : ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hz : Continuous z)
    (hs : ∀ t x, z t ≤ x → f t x = 0) (t : ℝ) :
    ∃ B : ℝ → ℝ, MemLp B 2 half ∧
      ∀ x : ℝ, 0 < x → ∀ s ∈ closedBall t 1, ‖f s x‖ ≤ ‖B x‖ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall t 1).bddAbove_image hz.continuousOn
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := M))).bddAbove_image hf.norm.continuousOn
  refine ⟨(Icc 0 M).indicator (fun _ => C),
    memLp_indicator_const _ measurableSet_Icc C (Or.inr isCompact_Icc.measure_lt_top.ne), ?_⟩
  intro x hx s h
  by_cases he : x ∈ Icc 0 M
  · rw [indicator_of_mem he, Real.norm_eq_abs]
    exact le_trans (hC ⟨(s,x), ⟨h, he⟩, rfl⟩) (le_abs_self C)
  · have hm : z s ≤ M := hM ⟨s, h, rfl⟩
    rw [hs s x (hm.trans (le_of_not_ge fun h' => he ⟨hx.le, h'⟩)), norm_zero]
    exact norm_nonneg _

/-- A continuous field whose spatial support has a continuous upper bound gives
a continuous curve of half-line L² classes. The bound may grow indefinitely. -/
theorem continuous_slices {f : ℝ → ℝ → ℂ} {z : ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hz : Continuous z)
    (hs : ∀ t x, z t ≤ x → f t x = 0) :
    ∃ g : ℝ → H, Continuous g ∧ ∀ t, ⇑(g t) =ᵐ[half] f t := by
  have mem (t : ℝ) : MemLp (f t) 2 half := by
    obtain ⟨B, hB, hb⟩ := spatial_majorant hf hz hs t
    apply hB.of_le (hf.uncurry_left t).aestronglyMeasurable
    filter_upwards [half_pos] with x hx
    exact hb x hx t (mem_closedBall_self zero_le_one)
  let g (t : ℝ) : H := (mem t).toLp _
  have he (t : ℝ) : ⇑(g t) =ᵐ[half] f t := (mem t).coeFn_toLp
  refine ⟨g, continuous_iff_continuousAt.mpr ?_, he⟩
  intro t
  obtain ⟨B, hB, hb⟩ := spatial_majorant hf hz hs t
  let D (s x : ℝ) := ‖f s x - f t x‖^2
  have hi : Integrable (fun x => (2:ℝ)^2 * ‖B x‖^2) half :=
    ((memLp_two_iff_integrable_sq_norm hB.1).mp hB).const_mul _
  have lim : Tendsto (fun s => ∫ x, D s x ∂half) (𝓝 t) (𝓝 (∫ _x : ℝ, (0:ℝ) ∂half)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall (fun s => (((mem s).1.sub (mem t).1).norm.pow 2))) ?_ hi ?_
    · filter_upwards [closedBall_mem_nhds t zero_lt_one] with s hs'
      filter_upwards [half_pos] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, two_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hb x hx s hs') (hb x hx t (mem_closedBall_self zero_le_one)))) 2
    · filter_upwards with x
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        (((hf.uncurry_right x).tendsto t).sub_const (f t x)).norm.pow 2
  have hd (s : ℝ) : (∫ x, D s x ∂half) = dist (g s) (g t)^2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (g s) (g t), he s, he t] with x hx h₁ h₂
    rw [real_inner_self_eq_norm_sq, hx, Pi.sub_apply, h₁, h₂]
  simp_rw [hd, integral_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt)

private theorem slice_norm {g : H} {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (he : ⇑g =ᵐ[half] fun x => (f x : ℂ)) (hs : ∀ x, L ≤ x → f x = 0) :
    ‖g‖ ^ 2 = ∫ x in (0:ℝ)..L, (f x)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hL]
  have e : half.restrict (Ioc 0 L) = volume.restrict (Ioc 0 L) := by
    unfold half
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc 0 L ⊆ Ioi 0 from fun _ h => h.1)]
  rw [← e, setIntegral_eq_integral_of_ae_compl_eq_zero (μ := half) (s := Ioc 0 L)]
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [real_inner_self_eq_norm_sq, hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · filter_upwards [half_pos] with x hx
    intro h
    rw [hs x (le_of_not_ge fun h' => h ⟨hx, h'⟩), zero_pow (by decide : 2 ≠ 0)]

theorem cost_lift {F : ℝ → ℝ → ℝ} {R ω η b : ℝ} (hR : 1 ≤ R) (hω : 0 ≤ ω)
    (hf : Continuous (Function.uncurry F))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, R+ω*t ≤ x → F t x = 0)
    (h : Corrector.Cost F R ω η b) :
    ∃ q : Forcing, ‖q‖^2 ≤ b ∧ Reads q (fun t x => ((Real.exp (η*t)*F t x : ℝ):ℂ)) := by
  let f (t x : ℝ) := ((Real.exp (η * max t 0) * F (max t 0) x : ℝ) : ℂ)
  have hc : Continuous (Function.uncurry f) := by
    have ht : Continuous (fun p : ℝ × ℝ => max p.1 0) :=
      continuous_fst.max continuous_const
    exact Complex.continuous_ofReal.comp ((continuous_const.mul ht).rexp.mul
      (hf.comp (ht.prodMk continuous_snd)))
  have hz : Continuous (fun t : ℝ => R + ω * max t 0) := by fun_prop
  have hb (t x : ℝ) (hx : R + ω * max t 0 ≤ x) : f t x = 0 := by
    unfold f
    rw [hs _ (le_max_right _ _) _ hx, mul_zero, Complex.ofReal_zero]
  obtain ⟨g, hg, he⟩ := continuous_slices hc hz hb
  have eg (t : ℝ) (ht : 0 ≤ t) :
      ⇑(g t) =ᵐ[half] fun x => ((Real.exp (η*t)*F t x : ℝ):ℂ) := by
    simpa only [f, max_eq_left ht] using he t
  have en : (fun t => ‖g t‖^2) =ᵐ[half]
      fun t => ∫ x in (0:ℝ)..(R+ω*t), (Real.exp (η*t)*F t x)^2 := by
    filter_upwards [half_pos] with t ht
    apply slice_norm (add_nonneg (zero_le_one.trans hR) (mul_nonneg hω ht.le)) (eg t ht.le)
    intro x hx
    rw [hs t ht.le x hx, mul_zero]
  have hm : MemLp g 2 half :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr (h.1.congr en.symm)
  let q : Forcing := hm.toLp g
  have eq : ⇑q =ᵐ[half] g := hm.coeFn_toLp
  refine ⟨q, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) h.2
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [eq, en] with t ht he'
    rw [real_inner_self_eq_norm_sq, ht]
    exact he'
  · filter_upwards [eq, half_pos] with t ht hpos
    rw [ht]
    exact eg t hpos.le

#print axioms continuous_slices
#print axioms cost_lift

end LengthGrowth.RotatingFront.Rows.Join
