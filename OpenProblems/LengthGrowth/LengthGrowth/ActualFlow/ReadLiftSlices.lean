import LengthGrowth.ActualFlow.ReadPath
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Joint measurability gives strong measurability of the spatial L² slices.
The spatial norm need only be finite for almost every time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

private theorem strong_of_dist (u : ℝ → H)
    (hd : ∀ c : H, Measurable (fun t => dist (u t) c)) : StronglyMeasurable u := by
  borelize (H : Type)
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (H : Type) :=
    Lp.SecondCountableTopology (μ := half) (E := ℂ) (p := 2)
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  choose! r hr hsub using (Metric.isOpen_iff.mp hs)
  obtain ⟨a, _, ha, hu⟩ := TopologicalSpace.isOpen_biUnion_countable s (fun c => Metric.ball c (r c))
    (fun _ _ => Metric.isOpen_ball)
  have he : (⋃ c ∈ a, Metric.ball c (r c)) = s := by
    rw [hu]
    exact Subset.antisymm (iUnion₂_subset hsub) fun c hc =>
      mem_iUnion₂.mpr ⟨c, hc, Metric.mem_ball_self (hr c hc)⟩
  simp only [← he, preimage_iUnion]
  exact MeasurableSet.biUnion ha fun c _ => measurableSet_lt (hd c) measurable_const

private theorem strong_slices {f : ℝ → ℝ → ℂ}
    (hf : Measurable (Function.uncurry f)) (hm : ∀ t, MemLp (f t) 2 half) :
    StronglyMeasurable (fun t => (hm t).toLp (f t)) := by
  refine strong_of_dist _ fun c => ?_
  have h : Measurable (fun p : ℝ × ℝ => ‖f p.1 p.2 - c p.2‖^2) :=
    (hf.sub ((Lp.stronglyMeasurable c).measurable.comp measurable_snd)).norm.pow_const 2
  have hi : Measurable (fun t => ∫ x, ‖f t x - c x‖^2 ∂half) :=
    h.stronglyMeasurable.integral_prod_right'.measurable
  have he (t : ℝ) : (∫ x, ‖f t x - c x‖^2 ∂half) = dist ((hm t).toLp (f t)) c ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hm t).toLp (f t)) c, (hm t).coeFn_toLp] with x hx hy
    rw [real_inner_self_eq_norm_sq, hx, Pi.sub_apply, hy]
  simpa only [he, Real.sqrt_sq dist_nonneg] using hi.sqrt

theorem measurable_slices {f : ℝ → ℝ → ℂ}
    (hf : Measurable (Function.uncurry f)) (hm : ∀ᵐ t ∂half, MemLp (f t) 2 half) :
    ∃ u : ℝ → H, StronglyMeasurable u ∧ ∀ᵐ t ∂half, ⇑(u t) =ᵐ[half] f t := by
  classical
  let s := {t | ¬ MemLp (f t) 2 half}
  let B := toMeasurable half s
  have hb : MeasurableSet B := measurableSet_toMeasurable _ _
  have hz : half B = 0 := (measure_toMeasurable s).trans (ae_iff.mp hm)
  let F (t x : ℝ) := if t ∈ B then (0:ℂ) else f t x
  have hF : Measurable (Function.uncurry F) :=
    Measurable.ite (hb.preimage measurable_fst) measurable_const hf
  have h (t : ℝ) : MemLp (F t) 2 half := by
    by_cases ht : t ∈ B
    · simp only [F, if_pos ht]
      exact MemLp.zero
    · simp only [F, if_neg ht]
      exact not_not.mp (fun hn => ht (subset_toMeasurable half s hn))
  refine ⟨_, strong_slices hF h, ?_⟩
  have he : ∀ᵐ t ∂half, t ∉ B := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hz
  filter_upwards [he] with t ht
  simpa only [F, if_neg ht] using (h t).coeFn_toLp

#print axioms measurable_slices

end LengthGrowth.RotatingFront.Rows.Join
