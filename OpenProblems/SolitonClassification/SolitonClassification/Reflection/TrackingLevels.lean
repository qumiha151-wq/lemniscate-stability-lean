import SolitonClassification.Reflection.PhysicalMultiplicity

/-! # Each simple limiting level supplies exactly one nearby parameter of the canonical family -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Fold
open Series

def Tracking (u : ℕ → ℝ) (x : ℝ) (T : ℕ → ℝ) :=
  Tendsto u atTop (𝓝 x) ∧ (∀ᶠ j in atTop, Series.scaled j (u j)=T j) ∧
    ∀ᶠ v in near x, Series.scaled v.1 v.2=T v.1 → v.2=u v.1

theorem track {x d : ℝ} (h : x∈Ioo (0:ℝ) 1) (q : angle x=d) (s : deriv angle x≠0)
    {T : ℕ → ℝ} (l : Tendsto T atTop (𝓝 d)) :
    ∃ u, Tracking u x T := by
  obtain ⟨A,k,g⟩ := (series h).2.2
  obtain ⟨U,b,e⟩ := Oval.extend l
  obtain ⟨w,r,i,m,y⟩ := level_roots (T:=U) (k.mono fun _ a => a.1) (k.mono fun _ a => a.2.symm)
    h.1 s (q.trans b.symm)
  let u (j : ℕ) := w j
  have t : Tendsto u atTop (𝓝 x) := by
    rw [←m]
    exact (w.continuous.tendsto _).comp ENat.tendsto_natCast_nhds_top
  refine ⟨u,t,?_,?_⟩
  · have a : Tendsto (fun j => (j,u j)) atTop (near x) := tendsto_id.prodMk t
    filter_upwards [y,a.eventually g] with j v p
    exact p.trans (v.1.trans (e j))
  filter_upwards [g,y.prod_mk (show ∀ᶠ z in 𝓝 x, z∈Metric.ball x r from Metric.ball_mem_nhds x i)]
    with v a c z
  exact (c.1.2 _ c.2 (a.symm.trans (z.trans (e v.1).symm))).symm

theorem scaled_iff {j : ℕ} (n : 0<j) (d t : ℝ) :
    Series.scaled j t=d ↔ angleOf j t=π+π/(j:ℝ)^2*d := by
  conv_rhs => lhs;rw [affine_turn n]
  simp [show (π/(j:ℝ)^2)≠0 by positivity]

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.track
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.scaled_iff
