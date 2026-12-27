import SolitonClassification.PitchSet.IncidentCells
import SolitonClassification.PitchSet.PitchLimit

/-! # An analytic arc of closed profiles ending at the homothetic limit -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation.PitchSet

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {p : Signature} {B b : ℝ} {m n : Marked}

theorem zero_arc {b : ℕ → ℝ} (h : ∀ i,b i∈rotating B)
    (v : Tendsto b atTop (𝓝 0)) :
    ∃ (p : ℕ → Signature) (m : Marked) (φ : ℕ → ℕ) (g : ℝ → Signature) (δ : ℝ),
      (∀ i,p i∈data B ∧ readPitch (p i)=b i) ∧
      m.Anchored ∧ ¬m.FlatBend ∧ m.rot=0 ∧ bendingAction m.curve≤2*B ∧
      StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 m.signature) ∧
      0<δ ∧ AnalyticOnNhd ℝ g (Ico 0 δ) ∧ g 0=m.signature ∧
      ∀ t∈Ioo 0 δ,∃ n : Marked,n.Anchored ∧ ¬n.FlatBend ∧
        n.rot≠0 ∧ bendingAction n.curve≤2*B ∧ n.signature=g t := by
  obtain ⟨p,m,φ,j,k,z,r,a,s,u,L⟩ := zero_subsequence h v
  let D (q : Signature) := q∈moving ∧ action q≤2*B ∧ readPitch q≠0
  have w : Decides m.signature D :=
    ((decide_returns _).and (decide_equilibrium _).neg).and
      ((Decides.le action_analytic contDiff_const).and
        (Decides.equation (show ContDiff ℝ ω readPitch from contDiff_apply _ _ _)).neg)
  have t : m.signature∈closure {q | D q} := by
    refine closure_mono ?_ L
    rintro q ⟨⟨⟨c,b⟩,v⟩,d⟩
    exact ⟨⟨⟨c.1,c.2.1⟩,b⟩,v,d⟩
  obtain ⟨g,c,y,e⟩ := endpoint_selection (n:=5) w t
  obtain ⟨δ,d,o⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (e.and (c.eventually_analyticAt.filter_mono nhdsWithin_le_nhds))
  refine ⟨p,m,φ,g,δ,j,k,z,r,a,s,u,d,?_,y,?_⟩
  · intro x b
    rcases b.1.eq_or_lt with i|i
    · rwa [←i]
    exact (o ⟨i,b.2⟩).2
  intro t ht
  obtain ⟨⟨h,i,j⟩,_⟩ := o ht
  obtain ⟨n,k,l,x,r,c⟩ := at_moving h
  exact ⟨n,k,l,by rwa [r],c.trans_le i,x⟩

end

end ClosedSimilarity.Preparation.PitchSet

#print axioms ClosedSimilarity.Preparation.PitchSet.zero_arc
