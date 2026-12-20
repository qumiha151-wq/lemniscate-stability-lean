import SolitonClassification.Reflection.CompactTail

/-! # Uniform separation of the physical endpoint residual in the shooting height -/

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

namespace Series

theorem read_endpoint {S : Flights} {N : ℕ} {t H : ℝ} {j : ℕ} {z : ℝ → State}
    (p : Running N S (t,H)) (b : N≤j) (h : Flight (t,H) j z) :
    sectionX S (t,H) j=(z 1).1.1 := by
  have f := p.2.2 j (by exact_mod_cast b)
  rw [sectionX,last_eq,Sampler.Solves.unique f h region_open field_cd
    (right_mem_Icc.mpr zero_le_one)]
  rfl

def Separated (j : ℕ) (t r c : ℝ) := ∀ H K : ℝ,
  dist H (quarterMass t)<r → dist K (quarterMass t)<r →
    ∀ z w, Flight (t,H) j z → Flight (t,K) j w →
      c*‖H-K‖≤‖(z 1).1.1-(w 1).1.1‖

theorem local_separation {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∃ r c : ℝ, 0<r ∧ 0<c ∧ ∀ᶠ x in near a, Separated x.1 x.2 r c := by
  obtain ⟨N,S,p⟩ := flights i.1 (quarterMass a)
  obtain ⟨M,d,c,h,k,u⟩ := Shooting.separation p.self_of_nhds.x_cd (simple_return i p)
  obtain ⟨b,v,w⟩ := Metric.mem_nhds_iff.mp p
  let r := min d b/2
  have y : 0<r := by unfold r;positivity
  refine ⟨r,c,y,k,?_⟩
  filter_upwards [(eventually_ge_atTop (max N M)).prod_mk (u.and
    (Eventually.and (show ∀ᶠ t in 𝓝 a, t∈Metric.ball a b from Metric.ball_mem_nhds a v) ((mass_cont.tendsto a).eventually
      (Metric.ball_mem_nhds _ y))))] with x j H K l m z q e f
  have t (H : ℝ) (a₁ : dist H (quarterMass x.2)<r) :
      Running N S (x.2,H) ∧ H∈Metric.ball (quarterMass a) d := by
    have a₂ : dist (quarterMass x.2) (quarterMass a)<r := j.2.2.2
    have a₃ : dist H (quarterMass a)<min d b :=
      (dist_triangle _ (quarterMass x.2) _).trans_lt (by unfold r at *;linarith)
    refine ⟨w ?_,(lt_min_iff.mp a₃).1⟩
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt j.2.2.1 (lt_min_iff.mp a₃).2
  obtain ⟨a₁,a₂⟩ := t H l
  obtain ⟨b₁,b₂⟩ := t K m
  obtain ⟨n,o⟩ := max_le_iff.mp j.1
  rw [←read_endpoint a₁ n e,←read_endpoint b₁ n f]
  exact j.2.1 x.1 (by exact_mod_cast o) H a₂ K b₂

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.local_separation
