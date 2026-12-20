import SolitonClassification.Transverse.EndpointProduct

/-! # Uniform convergence of the renormalized transverse displacement on the returning half -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Series

variable {L q c : ℝ} (f : Series L q c)

def subsequence (j : ℕ → ℕ) (h : Tendsto j atTop atTop) : Series L q c :=
  ⟨f.p ∘ j,f.grows.comp h⟩

def shape (a t : ℝ) := 6*γ*(-density (t*center)*a)

theorem inward_profile {a : ℝ} (o : Tendsto (fun n => (f.p n).offset) atTop (𝓝 a)) :
    TendstoUniformlyOn (fun n t => (f.p n).height (t*(f.p n).t))
      (shape a) atTop (Icc 0 1) := by
  have w : Continuous (shape a) := by
    have := density_cont
    unfold shape
    exact (((density_cont.comp (continuous_id.mul_const center)).neg).mul_const a).const_mul _
  apply sampled_uniform isCompact_Icc w.continuousOn
  intro j m b _ s d g
  have k (n) : s n*(f.p (j n)).t ∈ Icc 0 (f.p (j n)).t := by
    have i := (f.p (j n)).time_window.1
    exact ⟨mul_nonneg (d n).1 i,mul_le_of_le_one_left i (d n).2⟩
  exact (f.subsequence j m).height_limit (o.comp m) k (g.mul (f.terminal.comp m))

theorem edge_height {a : ℝ} (o : Tendsto (fun n => (f.p n).offset) atTop (𝓝 a)) :
    Tendsto (fun n => (f.p n).height 0) atTop (𝓝 0) := by
  have k := (f.inward_profile o).tendsto_at (left_mem_Icc.mpr zero_le_one)
  simpa [shape,density,waveHeight] using k

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.inward_profile
