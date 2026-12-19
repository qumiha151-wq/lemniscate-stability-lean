import SolitonClassification.Limits.NoPureRay

/-! # Outside the countably many ends, vanishing stress is locally zero off the origin -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def interfaces (Y W : ℝ → ℂ) := leftEnd W '' centers Y W ∪ rightEnd W '' centers Y W
def residual (Y W : ℝ → ℂ) := {x | Y x=0 ∧ W x=0}

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem interfaces_countable : (interfaces Y W).Countable :=
  (a.centers_countable.image _).union (a.centers_countable.image _)

theorem residual_closed : IsClosed (residual Y W) :=
  (isClosed_eq a.yc continuous_const).inter (isClosed_eq a.wc continuous_const)

theorem regular_window (g : 0<reach Y W s) :
    ∃ u v, s∈Ioo u v ∧ ∀ x∈Icc u v, 0<reach Y W x := by
  let r := reach Y W s/2
  have j : 0<r := by unfold r;positivity
  refine ⟨s-r,s+r,⟨by linarith,by linarith⟩,fun x hx => ?_⟩
  have b : dist s x ≤ r := by
    rw [Real.dist_eq,abs_le];constructor <;> linarith [hx.1,hx.2]
  have e := (a.reach_lipschitz.dist_le_mul s x)
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at e
  have l := (abs_le.mp (e.trans b)).2
  unfold r at l
  linarith

theorem quiet_near (h : W s=0) (p : 0<reach Y W s) (k : s∉interfaces Y W) :
    ∀ᶠ t in 𝓝 s, W t=0 := by
  obtain ⟨u,v,i,b⟩ := a.regular_window p
  have f := a.finite_meeting (i.1.trans i.2).le b
  have g : ∀ᶠ t in 𝓝 s, ∀ c∈meeting Y W u v, t∉Icc (leftEnd W c) (rightEnd W c) := by
    apply f.eventually_all.mpr
    intro c j
    apply isClosed_Icc.isOpen_compl.eventually_mem
    intro m
    rcases m.1.eq_or_lt with e|e
    · exact k (.inl ⟨c,j.1,e⟩)
    rcases m.2.eq_or_lt with d|d
    · exact k (.inr ⟨c,j.1,d.symm⟩)
    have l : s∈spanAt W c := by rw [(a.passage j.1).1];exact ⟨e,d⟩
    exact (norm_pos_iff.mp (active l)) h
  filter_upwards [g,Icc_mem_nhds i.1 i.2] with t j m
  by_contra q
  obtain ⟨c,l,r⟩ := a.contains (norm_pos_iff.mpr q)
  rw [(a.passage l).1] at r
  exact j c ⟨l,m.1.trans r.2.le,r.1.le.trans m.2⟩ (Ioo_subset_Icc_self r)

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.quiet_near
#print axioms ClosedSimilarity.Limits.Chain.interfaces_countable
