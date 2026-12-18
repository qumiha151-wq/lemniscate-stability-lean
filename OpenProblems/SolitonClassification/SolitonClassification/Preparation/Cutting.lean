import SolitonClassification.Preparation.Faces

/-! # Arbitrary further coordinate cuts in a fixed chart -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

open Polynomial
variable {S H : Finset (Space n → Polynomial ℝ)} {A : Set (Space n × ℝ)}
    {J : Set (Space (n+1) × ℝ)}

/-- Any finite list of extra coordinate-box cuts can be imposed
without first shrinking the chart to a smaller neighbourhood. -/
theorem impose_cuts {K : Set (Space n)} {a b : ℝ}
    (h : Adapt n K) (l : a<b) (d : ∀ j,v j≠0)
    (p : ∀ x∈K,∀ q∈S,Family x q) (u : ∀ q∈S,∀ x,q x≠0)
    (t : MapsTo (straighten o v) (ball o r) (K ×ˢ Ioo a b)) (i : J.Finite) :
    Tiles (fun B => Box (n+1) B ∧ Labelled S B) (slant o v ⁻¹' region o r J) := by
  classical
  obtain ⟨H,f,w⟩ := all_faces o d (i.insert (o,r))
  have g (x) (k : x∈K) (q) (j : q∈S ∪ H) : Family x q :=
    (Finset.mem_union.mp j).elim (p _ k q) fun m => (w q m).1 x
  have e (q) (j : q∈S ∪ H) (x) : q x≠0 :=
    (Finset.mem_union.mp j).elim (fun m => u _ m x) (fun m => (w _ m).2 x)
  obtain ⟨U,c,j⟩ := cylinder h l g
    (fun _ _ => Eventually.of_forall fun x q m => e q m x)
  refine j.select ?_ ?_ (fun _ _ k => ⟨k.1,k.2.mono Finset.subset_union_left⟩)
  · intro z b
    have m := t (show slant o v z∈ball o r from b.1)
    rw [straighten_slant _ (d 0)] at m
    exact ⟨c m.1,m.2⟩
  · exact fun _ _ k => k.2.inside k.1.connected
      fun y a => (f y a).mono Finset.subset_union_right

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

open Polynomial
variable {S H : Finset (Space n → Polynomial ℝ)} {A : Set (Space n × ℝ)}
    {J : Set (Space (n+1) × ℝ)}

theorem chamber {V : Set (Space n × ℝ)}
    (d : ∀ j,v j≠0) (w : ∀ A ⊆ V,Labelled S A → Tests F (slant o v '' A))
    (t : MapsTo (straighten o v) (ball o r) V)
    (i : Tiles (fun B => Box (n+1) B ∧ Labelled S B) (slant o v ⁻¹' region o r J)) :
    Tiles (fun B => Box (n+1) B ∧ Tests F B) (region o r J) := by
  have a : Function.Surjective (slant o v) :=
    fun y => ⟨_,slant_straighten o (d 0) y⟩
  have b : slant o v ⁻¹' region o r J ⊆ V := by
    intro z e
    have k := t (show slant o v z∈ball o r from e.1)
    rwa [straighten_slant _ (d 0)] at k
  rw [← image_preimage_eq (region o r J) a]
  exact i.image (slant_inj o (d 0)).injOn fun _ k e =>
    ⟨e.1.mapTo (local_of_smooth (slant_smooth _ _)) (local_of_smooth (straighten_smooth _ _))
      rfl (fun _ _ => straighten_slant _ (d 0) _),w _ (k.trans b) e.2⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

open Polynomial
variable {S H : Finset (Space n → Polynomial ℝ)} {A : Set (Space n × ℝ)}
    {J : Set (Space (n+1) × ℝ)}

theorem partition_near (ih : ∀ K : Set (Space n),IsCompact K → Adapt n K)
    (d : ∀ j,v j≠0) (k : Descent F (slant o v)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),∀ J : Set (Space (n+1) × ℝ),J.Finite →
      Tiles (fun B => Box (n+1) B ∧ Tests F B) (region o r J) := by
  obtain ⟨S,b,V,u,w⟩ := k
  have e : ∀ᶠ x in 𝓝 0,∀ q∈S,Family x q :=
    (eventually_all_finset S).mpr fun q j => (b q j).1.nearby
  obtain ⟨δ,p,c⟩ := Metric.nhds_basis_closedBall.mem_iff.mp e
  let K : Set (Space n) := closedBall 0 δ
  have k : Adapt n K := ih _ (isCompact_closedBall _ _)
  have t : Tendsto (straighten o v) (𝓝 o) (𝓝 0) := by
    simpa only [straighten_zero] using (straighten_smooth o v).continuous.tendsto o
  have m : K ×ˢ Ioo (-1:ℝ) 1 ∈ 𝓝 (0 : Space n × ℝ) :=
    prod_mem_nhds (closedBall_mem_nhds _ p) (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨ρ,h,g⟩ := Metric.mem_nhds_iff.mp (t (inter_mem u m))
  filter_upwards [eventually_lt_nhds h |>.filter_mono nhdsWithin_le_nhds] with r j J i
  have v' := (ball_subset_ball j.le : ball o r ⊆ ball o ρ).trans g
  exact chamber d w (fun _ i => (v' i).1)
    (impose_cuts k (show (-1:ℝ)<1 by norm_num) d (fun _ i => c i)
      (fun _ a => (b _ a).2) (fun _ i => (v' i).2) i)

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.impose_cuts
#print axioms ClosedSimilarity.Preparation.chamber
#print axioms ClosedSimilarity.Preparation.partition_near
