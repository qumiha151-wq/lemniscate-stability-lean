import LengthGrowth.ActualFlow.EdgeLimit
import LengthGrowth.ActualFlow.EdgePrimitive
import LengthGrowth.ActualFlow.EdgeAverage

/-! Steklov averages stay in the graph space and differentiate in the
zeroth observation. No spatial extension or spatial Fourier transform
is required for the time trace. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

variable {V : Submodule ℂ Jet} [CompleteSpace V]

private theorem avg_deriv (J : V →L[ℂ] H)
    {u : ℝ → V} {v : ℝ → H} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (he : Weak (fun t => J (u t)) v) (h t : ℝ) :
    HasDerivAt (fun r => J (avg h u r)) (avg h v t) t := by
  obtain ⟨U,hc,hU,hf⟩ := weak_primitive (J.comp_memLp' hu) hv he
  let F (x : ℝ) := ∫ r in (0:ℝ)..x, U r
  have dF (x : ℝ) : HasDerivAt F (U x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have eg : (fun r => J (avg h u r)) = fun r => h⁻¹ • (F (r+h) - F r) := by
    funext r
    have hu' : IntervalIntegrable u volume r (r+h) :=
      ((hu.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    unfold avg F
    rw [J.map_smul_of_tower,← J.intervalIntegral_comp_comm hu',
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    exact congrArg (h⁻¹ • ·) (intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae hU.symm))
  rw [eg,avg,← hf]
  have hd : HasDerivAt (fun r => F (r+h)) (U (t+h)) t := by
    simpa [Function.comp_def] using (dF (t+h)).scomp t ((hasDerivAt_id' t).add_const h)
  exact (hd.sub (dF t)).const_smul h⁻¹

theorem weak_trace (J B K : V →L[ℂ] H)
    (h : ∀ d e : V, inner ℂ (B d) (B e) = inner ℂ (J d) (K e))
    {u : ℝ → V} {v : ℝ → H} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (he : Weak (fun t => J (u t)) v) :
    ∃ U : ℝ → H, Continuous U ∧ U =ᵐ[volume] (fun t => B (u t)) ∧
      ∀ t, ‖U t‖ ^ 2 ≤ 2 * ‖hv.toLp _‖ * ‖K‖ * ‖hu.toLp _‖ := by
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hl : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨U,hU,ha,hb⟩ := trace_limit J B K h (fun n => avg_continuous hu (r n))
    (fun n => avg_memLp hu (hr n)) (fun n => avg_continuous hv (r n))
    (fun n => avg_memLp hv (hr n)) (fun n => avg_deriv J hu hv he (r n))
    (avg_toLp hu r hr hl) (avg_toLp hv r hr hl)
  refine ⟨U,hU,?_,hb⟩
  filter_upwards [ha,hu.coeFn_toLp] with t ht he'
  exact ht.trans (congrArg B he')

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.weak_trace
