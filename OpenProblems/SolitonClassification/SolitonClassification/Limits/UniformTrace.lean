import SolitonClassification.Limits.MinimumPeriod

/-! # From compact convergence to uniform control of a whole sequence -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem uniform_from_subsequences {E : Type} [MetricSpace E] {f : ℕ → ℝ → E}
    {F : ℝ → E} {I : Set ℝ} (k : IsCompact I) (c : Continuous F)
    (h : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      ∃ v : ℕ → ℕ, Tendsto v atTop atTop ∧ ∀ t ∈ I,
        Tendsto (fun p => f (u (v p.1)) p.2) (focus t) (𝓝 (F t))) :
    TendstoUniformlyOn f F atTop I := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε p
  by_contra j
  rw [not_eventually,frequently_atTop] at j
  push Not at j
  choose u hu x m b using j
  obtain ⟨v,_,d⟩ := h u (tendsto_atTop_mono hu tendsto_id)
  obtain ⟨t,i,r,hr,l⟩ := k.tendsto_subseq (x:=x ∘ v) (fun n => m (v n))
  have e := (d t i).comp (hr.tendsto_atTop.prodMk l)
  have g := (c.continuousAt.tendsto.comp l).dist e
  rw [dist_self] at g
  exact p.not_ge (ge_of_tendsto g (Eventually.of_forall fun n => b (v (r n))))

/-- Express both fields in the frame of the marked maximum stress. -/
def orient (Y W : ℝ → ℂ) (t : ℝ) :=
  (Y t*conj (W 0), W t*conj (W 0))
def Profile.aligned (p : Profile) := orient p.slow.Y p.slow.W

theorem Convergence.aligned {z : ℕ → Motion} {Y W : ℝ → ℂ} (a : Convergence z Y W)
    (t : ℝ) : Tendsto (fun p => orient (z p.1).Y (z p.1).W p.2)
      (focus t) (𝓝 (orient Y W t)) := by
  have g : Tendsto (fun p => conj ((z p.1).W 0)) (focus t) (𝓝 (conj (W 0))) := by
    simpa only [focus,Function.comp_apply,Function.comp_def] using
      (Complex.continuous_conj.tendsto _).comp
        ((a.value 0).comp (tendsto_fst (g:=𝓝 t)))
  exact ((a.pos t).mul g).prodMk_nhds ((a.stress t).mul g)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.uniform_from_subsequences
#print axioms ClosedSimilarity.Limits.Convergence.aligned
