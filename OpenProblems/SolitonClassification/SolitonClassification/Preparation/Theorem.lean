import SolitonClassification.Preparation.Selectors

/-! # Finite disjoint classification on every length band -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

def band (S : Set Signature) (M : ℝ) := {q | q∈S ∧ q 0≤M}

theorem tile_band (M : ℝ) (valid : ∀ p∈S,Canonical p)
    (mob : ∀ p∈moving,Decides p (fun q => q∈S ∧ ¬equilibrium q))
    (circle : ∀ p : Signature,0<p 0 → Decides p (fun q => q∈S ∧ equilibrium q)) :
    Tiles (Box 4) (band S M) := by
  let T := {q : Signature | (q∈S ∧ ¬equilibrium q) ∧ q 0≤M}
  let U := {q : Signature | (q∈S ∧ equilibrium q) ∧ q 0≤M}
  have t : T ⊆ {q : Signature | Canonical q ∧ q 0≤M} :=
    fun _ e => ⟨valid _ e.1.1,e.2⟩
  have u : U ⊆ {q : Signature | Canonical q ∧ q 0≤M} :=
    fun _ e => ⟨valid _ e.1.1,e.2⟩
  have l (p : Signature) : Decides p (fun q => q 0≤M) :=
    Decides.le (contDiff_apply _ _ _) contDiff_const
  have a : Tiles (Box 5) T := partition_closure ((band_bounded M).subset t) (fun p h =>
    (mob p (moving_limit (M:=M) h (fun _ e => t e) (fun _ e => e.1.2))).and (l p))
  have b : Tiles (Box 5) U := partition_closure ((band_bounded M).subset u) (fun p h =>
    (circle p (band_limit (M:=M) (closure_mono u h)).1).and (l p))
  have e : band S M=T ∪ U := by
    ext x; simp only [band,T,U,mem_union,mem_ofPred_eq];tauto
  have h : Tiles (Box 5) (band S M) :=
    e.symm ▸ a.on_or b (disjoint_left.mpr fun _ l r => l.1.2 r.1.2)
  refine h.mono fun A i j => Box.thin j ?_
  exact Set.eq_empty_of_subset_empty ((interior_mono (show A ⊆ {p | Canonical p}
    from fun _ r => valid _ (i r).1)).trans no_interior.le)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

/-- Three finite disjoint classifications on every length band.
The first retains all traversals, the second retains primitive directed
curves, and the third retains a single representative of each image. -/
theorem finite_classification (M : ℝ) :
    Tiles (Box 4) (band {p | Canonical p} M) ∧
    Tiles (Box 4) (band base M) ∧ Tiles (Box 4) (band portraits M) :=
  ⟨tile_band M (fun _ e => e) (fun _ => canonical_moving) (fun _ => canonical_fixed),
   tile_band M (fun _ e => prime_canonical e) (fun _ => prime_moving) (fun _ => prime_fixed),
   tile_band M (fun _ e => prime_canonical e.1) (fun _ => portraits_moving)
     (fun _ => portraits_fixed)⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.tile_band
#print axioms ClosedSimilarity.Preparation.finite_classification
