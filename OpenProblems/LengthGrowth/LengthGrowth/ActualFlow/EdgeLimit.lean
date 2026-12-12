import LengthGrowth.ActualFlow.EdgeEnergy
import LengthGrowth.ActualFlow.EdgeResponse

/-! Pass an energy estimate to the limit of regular time curves.
Only the zeroth observation needs a time derivative. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

variable {V : Submodule ℂ Jet}

private theorem uniform_limit {F : ℕ → ℝ → H} {b : ℕ × ℕ → ℝ}
    (hc : ∀ n, Continuous (F n)) (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ m n t, ‖F m t - F n t‖ ^ 2 ≤ b (m,n)) :
    ∃ U : ℝ → H, Continuous U ∧ ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (U t)) := by
  have h : UniformCauchySeqOn F atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (hb.eventually (gt_mem_nhds (show (0:ℝ) < ε^2 by positivity)))
    refine ⟨max N.1 N.2,fun m hm n hn t _ => ?_⟩
    have hs := (he m n t).trans_lt (hN (m,n)
      ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hn⟩)
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hs
  choose U hU using fun t : ℝ => cauchySeq_tendsto_of_complete (h.cauchySeq (mem_univ t))
  have hl := tendstoUniformlyOn_univ.mp (h.tendstoUniformlyOn_of_tendsto (fun t _ => hU t))
  exact ⟨U,hl.continuous (Eventually.of_forall hc).frequently,hU⟩

private theorem pair_error {X : Type} [NormedAddCommGroup X] {a : ℕ → X} {w : X}
    (h : Tendsto a atTop (𝓝 w)) :
    Tendsto (fun k : ℕ × ℕ => ‖a k.1 - a k.2‖) atTop (𝓝 0) := by
  rw [← prod_atTop_atTop_eq]
  simpa using ((h.comp tendsto_fst).sub (h.comp tendsto_snd)).norm

/-- The spatial observations converge uniformly even though the fourth
derivatives are only controlled in the time integral norm. -/
theorem trace_limit (J B K : V →L[ℂ] H)
    (h : ∀ d e : V, inner ℂ (B d) (B e) = inner ℂ (J d) (K e))
    {u : ℕ → ℝ → V} {v : ℕ → ℝ → H}
    (hu : ∀ n, Continuous (u n)) (hu2 : ∀ n, MemLp (u n) 2 volume)
    (hc : ∀ n, Continuous (v n)) (hv2 : ∀ n, MemLp (v n) 2 volume)
    (hv : ∀ n t, HasDerivAt (fun r => J (u n r)) (v n t) t)
    {p : Time V} {q : Time H}
    (hp : Tendsto (fun n => (hu2 n).toLp _) atTop (𝓝 p))
    (hq : Tendsto (fun n => (hv2 n).toLp _) atTop (𝓝 q)) :
    ∃ U : ℝ → H, Continuous U ∧ U =ᵐ[volume] (fun t => B (p t)) ∧
      ∀ t, ‖U t‖ ^ 2 ≤ 2 * ‖q‖ * ‖K‖ * ‖p‖ := by
  let b (k : ℕ × ℕ) := 2 * ‖(hv2 k.1).toLp _ - (hv2 k.2).toLp _‖ * ‖K‖ *
    ‖(hu2 k.1).toLp _ - (hu2 k.2).toLp _‖
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (((pair_error hq).const_mul 2).mul_const ‖K‖).mul (pair_error hp)
  have he (m n : ℕ) (t : ℝ) : ‖B (u m t) - B (u n t)‖ ^ 2 ≤ b (m,n) := by
    rw [← map_sub]
    refine energy_bound J B K h ((hu m).sub (hu n)) ((hu2 m).sub (hu2 n))
      ((hc m).sub (hc n)) ((hv2 m).sub (hv2 n)) ?_ t
    intro s
    simp only [Pi.sub_apply,map_sub]
    exact (hv m s).sub (hv n s)
  obtain ⟨U,hU,hl⟩ := uniform_limit (F := fun n t => B (u n t))
    (fun n => B.continuous.comp (hu n)) hb he
  refine ⟨U,hU,?_,fun t => ?_⟩
  · obtain ⟨φ,hφ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
    filter_upwards [ha,ae_all_iff.mpr fun n => (hu2 n).coeFn_toLp] with t ht ht'
    have hpt : Tendsto (fun n => u (φ n) t) atTop (𝓝 (p t)) :=
      ht.congr' (Eventually.of_forall fun n => ht' (φ n))
    exact tendsto_nhds_unique ((hl t).comp hφ.tendsto_atTop) ((B.continuous.tendsto _).comp hpt)
  · exact le_of_tendsto_of_tendsto' ((hl t).norm.pow 2)
      (((hq.norm.const_mul 2).mul_const ‖K‖).mul hp.norm)
      (fun n => energy_bound J B K h (hu n) (hu2 n) (hc n) (hv2 n) (hv n) t)

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.trace_limit
