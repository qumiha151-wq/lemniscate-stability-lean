import SolitonClassification.Ray.DiameterLength

/-! # Uniform convergence from moving samples, with extension by reflection -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem sampled_uniform {E : Type*} [PseudoMetricSpace E]
    {K : Set ℝ} (k : IsCompact K) {F : ℕ → ℝ → E} {g : ℝ → E}
    (u : ContinuousOn g K)
    (t : ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ a ∈ K, ∀ s : ℕ → ℝ,
      (∀ n, s n ∈ K) → Tendsto s atTop (𝓝 a) →
      Tendsto (fun n => F (j n) (s n)) atTop (𝓝 (g a))) :
    TendstoUniformlyOn F g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  by_contra h
  obtain ⟨φ,i,m⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  simp only [not_forall,not_lt,exists_prop] at m
  choose s v y using m
  obtain ⟨a,r,ψ,j,p⟩ := k.tendsto_subseq v
  have c := (u a r).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨p,Eventually.of_forall (fun n => v _)⟩)
  have d := t (φ ∘ ψ) (i.tendsto_atTop.comp j.tendsto_atTop) a r (s ∘ ψ) (fun n => v _) p
  have w := c.dist d
  rw [dist_self] at w
  obtain ⟨n,b⟩ := (w.eventually (gt_mem_nhds e)).exists
  exact (y (ψ n)).not_gt b

def flipPair (x : ℂ × ℂ) := (-conj x.1,conj x.2)

theorem flip_dist (x y : ℂ × ℂ) : dist (flipPair x) (flipPair y) = dist x y := by
  simp [Prod.dist_eq,flipPair,Complex.dist_conj_conj]

theorem reflect_uniform {F : ℕ → ℝ → ℂ × ℂ} {g : ℝ → ℂ × ℂ}
    (v : TendstoUniformlyOn F g atTop (Icc (-1) 0))
    (m : ∀ n t, F n (-t) = flipPair (F n t)) (a : ∀ t, g (-t) = flipPair (g t)) :
    TendstoUniformlyOn F g atTop (Icc (-1) 1) := by
  rw [Metric.tendstoUniformlyOn_iff] at *
  intro ε e
  filter_upwards [v ε e] with n h
  intro t i
  rcases le_total t 0 with b | b
  · exact h t ⟨i.1,b⟩
  have r := h (-t) ⟨by linarith only [i.2],neg_nonpos.mpr b⟩
  rwa [m,a,flip_dist] at r

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.sampled_uniform
#print axioms ClosedSimilarity.Limits.Ray.reflect_uniform
