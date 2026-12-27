import SolitonClassification.PitchSet.PitchGap

/-! # A least-energy realization and a noncircular homothetic limit -/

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

theorem at_moving (h : p∈moving) :
    ∃ m : Marked,m.Anchored ∧ ¬m.FlatBend ∧
      m.signature=p ∧ m.rot=readPitch p ∧ bendingAction m.curve=action p := by
  obtain ⟨m,i,rfl⟩ := realizes h.1.1 h.1.2
  exact ⟨m,i,mt (equilibrium_iff i).mpr h.2,rfl,rfl,
    (action_intrinsic h.1 ((normalized_iff i).mpr (Similar.refl m))).symm⟩

theorem minimum (w : b∈allPitches) :
    ∃ m : Marked,m.dil=1 ∧ ¬m.FlatBend ∧ m.rot=b ∧
      ∀ n : Marked,n.dil=1 → ¬n.FlatBend → n.rot=b →
        bendingAction m.curve/2≤bendingAction n.curve/2 := by
  obtain ⟨B,h,_⟩ := w
  rw [spectrum_eq] at h
  obtain ⟨p,l,e⟩ := h
  have a := (cap_compact B).1.inter_right (isClosed_eq continuous_pitch (continuous_const (y:=b)))
  obtain ⟨q,v,u⟩ := a.exists_isMinOn ⟨p,subset_closure l,e⟩ action_analytic.continuous.continuousOn
  obtain ⟨k,j⟩ := (cap_compact B).2 q v.1
  obtain ⟨m,c,g,_,x,y⟩ := at_moving k
  refine ⟨m,c.scale,g,x.trans v.2,?_⟩
  intro n i z t
  rw [y]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  by_cases d : bendingAction n.curve≤2*B
  · obtain ⟨r,o,f,_,s⟩ := representative i z d
    exact (u (show r∈_ from ⟨subset_closure o,f.trans t⟩)).trans_eq s
  exact j.trans (le_of_not_ge d)

theorem zero_subsequence {b : ℕ → ℝ} (h : ∀ i,b i∈rotating B)
    (v : Tendsto b atTop (𝓝 0)) :
    ∃ (p : ℕ → Signature) (m : Marked) (φ : ℕ → ℕ),
      (∀ i,p i∈data B ∧ readPitch (p i)=b i) ∧
      m.Anchored ∧ ¬m.FlatBend ∧ m.rot=0 ∧ bendingAction m.curve≤2*B ∧
      StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 m.signature) ∧
      m.signature∈closure {q | q∈data B ∧ readPitch q≠0} := by
  have R (i : ℕ) : ∃ p∈data B,readPitch p=b i := by
    change b i∈readPitch '' data B
    rw [←spectrum_eq];exact (h i).1
  choose f j l using R
  obtain ⟨q,t,φ,u,w⟩ := (cap_compact B).1.tendsto_subseq
    (x:=f) (fun i => subset_closure (j i))
  obtain ⟨k,o⟩ := (cap_compact B).2 q t
  obtain ⟨m,c,g,r,x,y⟩ := at_moving k
  have a : Tendsto (readPitch ∘ f ∘ φ) atTop (𝓝 0) :=
    (v.comp u.tendsto_atTop).congr' (Eventually.of_forall fun i => (l (φ i)).symm)
  have e := tendsto_nhds_unique (continuous_pitch.continuousAt.tendsto.comp w) a
  refine ⟨f,m,φ,fun i => ⟨j i,l i⟩,c,g,x.trans e,y.trans_le o,u,r.symm ▸ w,?_⟩
  rw [r]
  exact mem_closure_of_tendsto w (Eventually.of_forall fun i =>
    ⟨j (φ i),fun d => (h (φ i)).2 ((l (φ i)).symm.trans d)⟩)

end

end ClosedSimilarity.Preparation.PitchSet

#print axioms ClosedSimilarity.Preparation.PitchSet.minimum
#print axioms ClosedSimilarity.Preparation.PitchSet.zero_subsequence
