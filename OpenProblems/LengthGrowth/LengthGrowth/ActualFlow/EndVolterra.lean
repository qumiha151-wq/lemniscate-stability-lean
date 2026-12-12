import LengthGrowth.ActualFlow.ScaleLength
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-! A Volterra equation for the endpoint displacement. The primitive vanishes
on negative time, so the fixed point lives on the whole real line. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 900000

private def accum (g : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..(max t 0), g s

private theorem accum_cont {g : ℝ → ℝ} (hg : Integrable g half) : Continuous (accum g) := by
  let G := (Ioi (0:ℝ)).indicator g
  have hi : Integrable G volume := (integrable_indicator_iff measurableSet_Ioi).mpr hg
  have hc := (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0).comp
    (continuous_id.max continuous_const : Continuous (fun t : ℝ => max t 0))
  apply hc.congr
  intro t
  change (∫ s in (0:ℝ)..(max t 0), G s) = ∫ s in (0:ℝ)..(max t 0), g s
  rw [intervalIntegral.integral_of_le (le_max_right t 0),
    intervalIntegral.integral_of_le (le_max_right t 0)]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hs => indicator_of_mem hs.1 _

private theorem accum_bound {g : ℝ → ℝ} (hg : Integrable g half) (t : ℝ) :
    |accum g t| ≤ ∫ s, |g s| ∂half := by
  refine (intervalIntegral.abs_integral_le_integral_abs (le_max_right t 0)).trans ?_
  rw [intervalIntegral.integral_of_le (le_max_right t 0)]
  exact setIntegral_mono_set hg.abs (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hx => hx.1)

private theorem accum_sub {g k : ℝ → ℝ} (hg : Integrable g half) (hk : Integrable k half)
    (t : ℝ) : accum g t - accum k t = accum (g-k) t := by
  have hsub : Ioc 0 (max t 0) ⊆ Ioi 0 := fun _ hx => hx.1
  have hi {u : ℝ → ℝ} (hu : Integrable u half) : IntervalIntegrable u volume 0 (max t 0) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right t 0)).mpr
      (IntegrableOn.mono_set (show IntegrableOn u (Ioi 0) volume from hu) hsub)
  exact (intervalIntegral.integral_sub (hi hg) (hi hk)).symm

private abbrev EndBall := closedBall (0 : ℝ →ᵇ ℝ) (1/2)

private theorem endBall_bound (b : EndBall) (s : ℝ) : |b.val s| ≤ 1/2 := by
  have h := b.property
  rw [mem_closedBall, dist_zero_right] at h
  rw [← Real.norm_eq_abs]
  exact (b.val.norm_coe_le_norm s).trans h

theorem end_volterra {f : ℝ → ℝ → ℝ} {M N : ℝ → ℝ}
    (hm : Integrable M half) (hn : Integrable N half)
    (hb : (∫ t, M t ∂half) ≤ 1/4) (hc : (∫ t, N t ∂half) ≤ 1/2)
    (h0 : ∀ᵐ t ∂half, |f t 0| ≤ M t)
    (hl : ∀ᵐ t ∂half, ∀ b c : ℝ, |b| ≤ 1/2 → |c| ≤ 1/2 →
      |f t b - f t c| ≤ N t * |b-c|)
    (hf : ∀ b : ℝ → ℝ, Continuous b → (∀ t : ℝ, |b t| ≤ 1/2) →
      AEStronglyMeasurable (fun t => f t (b t)) half) :
    ∃ b : ℝ → ℝ, Continuous b ∧ (∀ t, |b t| ≤ 1/2) ∧
      ∀ t : ℝ, b t = ∫ s in (0:ℝ)..(max t 0), f s (b s) := by
  have hn0 : ∀ᵐ t ∂half, 0 ≤ N t := by
    filter_upwards [hl] with t h
    have h' := (abs_nonneg _).trans (h (1/2) 0 (by norm_num) (by norm_num))
    norm_num at h'
    linarith
  let G (b : EndBall) (s : ℝ) := f s (b.val s)
  have hdom (b : EndBall) : ∀ᵐ t ∂half, |G b t| ≤ M t + N t * (1/2) := by
    filter_upwards [hl, h0, hn0] with t h h' ht
    have d := h (b.val t) 0 (endBall_bound b t) (by norm_num)
    rw [sub_zero] at d
    rw [show G b t = f t 0 + (f t (b.val t) - f t 0) by unfold G; ring]
    exact (abs_add_le _ _).trans (add_le_add h'
      (d.trans (mul_le_mul_of_nonneg_left (endBall_bound b t) ht)))
  have hmaj : Integrable (fun t => M t + N t * (1/2)) half := hm.add (hn.mul_const _)
  have hint (b : EndBall) : Integrable (G b) half := by
    apply hmaj.mono' (hf b.val b.val.continuous (endBall_bound b))
    simpa only [Real.norm_eq_abs] using hdom b
  have hbnd (b : EndBall) (t : ℝ) : ‖accum (G b) t‖ ≤ 1/2 := by
    rw [Real.norm_eq_abs]
    refine (accum_bound (hint b) t).trans ((integral_mono_ae (hint b).abs hmaj (hdom b)).trans ?_)
    rw [integral_add hm (hn.mul_const _), integral_mul_const]
    linarith
  let T (b : EndBall) : EndBall :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (accum (G b))
      (accum_cont (hint b)) (1/2) (hbnd b), by
        rw [mem_closedBall, dist_zero_right]
        exact (BoundedContinuousFunction.norm_le (by norm_num)).mpr (hbnd b)⟩
  let q : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hT : ContractingWith q T := by
    refine ⟨show (1:ℝ)/2 < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro b c
    change dist (T b).val (T c).val ≤ (1:ℝ)/2 * dist b c
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro t
    change dist (accum (G b) t) (accum (G c) t) ≤ _
    rw [Real.dist_eq, accum_sub (hint b) (hint c)]
    have hd : ∀ᵐ s ∂half, |(G b - G c) s| ≤ N s * dist b c := by
      filter_upwards [hl, hn0] with s hs hns
      refine (hs _ _ (endBall_bound b s) (endBall_bound c s)).trans
        (mul_le_mul_of_nonneg_left ?_ hns)
      rw [← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := b.val) (g := c.val) s
    have hi := (hint b).sub (hint c)
    refine (accum_bound hi t).trans
      ((integral_mono_ae hi.abs (hn.mul_const (dist b c)) hd).trans ?_)
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hc dist_nonneg
  let : CompleteSpace EndBall := isClosed_closedBall.completeSpace_coe
  let z : EndBall := ⟨0, mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1/2)⟩
  obtain ⟨b, he, _⟩ := hT.exists_fixedPoint z (edist_ne_top _ _)
  refine ⟨b.val, b.val.continuous, endBall_bound b, fun t => ?_⟩
  exact congrArg (fun c : EndBall => c.val t) he.eq.symm

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.end_volterra
