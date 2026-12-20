import SolitonClassification.Reflection.UniformPrimitive

/-! # One quantitative implicit neighbourhood valid for all ratios in a compact set -/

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

theorem compact_separation {K : Set ℝ} (k : IsCompact K) (u : K⊆Ioo (0:ℝ) 1) :
    ∃ r : ℝ, 0<r ∧ ∀ᶠ j in atTop, ∀ t∈K, Separated j t r r := by
  let b (n : ℕ) := 1/(n+1:ℝ)
  have h : ∀ᶠ n in atTop, ∀ t∈K, ∀ j : ℕ, n≤j → Separated j t (b n) (b n) := by
    apply compact_tail k
    intro a i
    obtain ⟨r,c,m,l,w⟩ := local_separation (u i)
    obtain ⟨p,y,q,v,e⟩ := eventually_prod_iff.mp w
    obtain ⟨n,z⟩ := eventually_atTop.mp y
    have g : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [((eventually_ge_atTop n).and
      (g.eventually (gt_mem_nhds (lt_min m l)))).prod_mk v] with x d j t H L f a₁ Z W z₁ z₂
    have a₂ : b x.1<min r c := d.1.2
    obtain ⟨i₁,i₂⟩ := lt_min_iff.mp a₂
    exact (mul_le_mul_of_nonneg_right i₂.le (norm_nonneg _)).trans
      (e (z j (d.1.1.trans t)) d.2 H L (f.trans i₁) (a₁.trans i₁) Z W z₁ z₂)
  obtain ⟨n,y⟩ := h.exists
  exact ⟨b n,by unfold b;positivity,(eventually_ge_atTop n).mono fun j p t i => y t i j p⟩

theorem uniform_implicit {K : Set ℝ} (k : IsCompact K) (u : K⊆Ioo (0:ℝ) 1) :
    ∃ r : ℝ, 0<r ∧ ∀ᶠ j in atTop, ∀ t∈K,
      dist (height j t) (quarterMass t)<r ∧ Separated j t r r ∧
      ∀ H z, dist H (quarterMass t)<r → Hits t H j z → H=height j t := by
  obtain ⟨r,b,w⟩ := compact_separation k u
  have v : TendstoUniformlyOn height quarterMass atTop K := by
    simpa only [iteratedDeriv_zero] using compact_derivatives k
      (fun t h => (series (u h)).1) 0
  have c := compact_tail k (W:=Smooth) (fun t h => smooth_near (u h))
  refine ⟨r,b,?_⟩
  filter_upwards [w,Metric.tendstoUniformlyOn_iff.mp v _ b,c] with j e d h t m
  have x : dist (height j t) (quarterMass t)<r := by rw [dist_comm];exact d t m
  refine ⟨x,e t m,fun H z a y => ?_⟩
  have g := (branch j t).hits
  rw [(h t m).selected.1,(h t m).selected.2.1] at g
  have f := e t m H (height j t) a x z _ y.solves g.solves
  rw [y.hit,g.hit,sub_zero,norm_zero] at f
  by_contra n
  exact (mul_pos b (norm_pos_iff.mpr (sub_ne_zero.mpr n))).not_ge f

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.uniform_implicit
