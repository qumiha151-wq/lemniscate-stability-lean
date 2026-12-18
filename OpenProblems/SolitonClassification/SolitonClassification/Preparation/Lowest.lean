import SolitonClassification.Preparation.Bands

/-! # Removing the lowest root -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {A : Set E} {R : E → Set ℝ} {r s : E → ℝ} {x : E} {L : Filter E} {m : ℕ}

def Moves (R : E → Set ℝ) (A : Set E) :=
  ∀ x∈A,Tracks R x (𝓝[A] x)

theorem Tracks.count (h : Tracks R x L) :
    ∀ᶠ y in L,(R x).ncard=(R y).ncard := by
  obtain ⟨_,g,_,e⟩ := h
  filter_upwards [e] with y w
  rw [← w.2,w.1.injOn.ncard_image]

theorem Moves.count (u : Moves R A) (c : IsPreconnected A) (i : x∈A) :
    ∀ y∈A,(R y).ncard=(R x).ncard :=
  fun _ k => c.induction₂ (fun x y => (R x).ncard=(R y).ncard)
    (fun _ e => (u _ e).count)
    (fun _ _ _ _ _ _ i j => i.trans j) (fun _ _ _ _ i => i.symm) k i

theorem finite_least {S : Set ℝ} (i : S.Finite) (e : S.Nonempty) :
    IsLeast S (sInf S) := by
  obtain ⟨m,h,k⟩ := i.exists_minimal e
  have a : IsLeast S m := ⟨h,fun _ j => le_of_not_gt fun v => v.not_ge (k j v.le)⟩
  rwa [a.csInf_eq]

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {A : Set E} {R : E → Set ℝ} {r s : E → ℝ} {x : E} {L : Filter E} {m : ℕ}

def lowest (R : E → Set ℝ) (x : E) := sInf (R x)
def rest (R : E → Set ℝ) (x : E) := R x \ {lowest R x}

theorem lowest_image {S T : Set ℝ} {g : ℝ → ℝ} (m : IsLeast S (sInf S))
    (i : StrictMonoOn g S) (e : g '' S=T) : g (sInf S)=sInf T := by
  have a : IsLeast T (g (sInf S)) := by
    rw [← e]
    refine ⟨mem_image_of_mem _ m.1,?_⟩
    rintro _ ⟨z,v,rfl⟩
    exact i.monotoneOn m.1 v (m.2 v)
  exact a.csInf_eq.symm

theorem rest_image {S T : Set ℝ} {g : ℝ → ℝ} (m : IsLeast S (sInf S))
    (i : StrictMonoOn g S) (e : g '' S=T) :
    g '' (S \ {sInf S})=T \ {sInf T} := by
  rw [i.injOn.image_sdiff,inter_singleton_of_mem m.1,image_singleton,e,lowest_image m i e]

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {A : Set E} {R : E → Set ℝ} {r s : E → ℝ} {x : E} {L : Filter E} {m : ℕ}

theorem Moves.minimal (h : Moves R A) (p : ∀ y∈A,(R y).Nonempty) (x : E) (e : x∈A) :
    IsLeast (R x) (lowest R x) :=
  finite_least (h _ e).1 (p _ e)

theorem Moves.lowest_extension (h : Moves R A) (p : ∀ y∈A,(R y).Nonempty) :
    LocalMap (lowest R) A := by
  intro x e
  obtain ⟨_,g,b,w⟩ := h _ e
  have m := h.minimal p x e
  refine ⟨g (lowest R x),(b _ m.1).1,?_⟩
  filter_upwards [w] with y k using lowest_image m k.1 k.2

theorem Tracks.rest (h : Tracks R x L) (p : (R x).Nonempty) :
    Tracks (rest R) x L := by
  obtain ⟨f,g,b,w⟩ := h
  have m := finite_least f p
  refine ⟨f.subset (fun _ k => k.1),g,fun _ k => b _ k.1,?_⟩
  filter_upwards [w] with y k
  exact ⟨k.1.mono fun _ u => u.1,rest_image m k.1 k.2⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {A : Set E} {R : E → Set ℝ} {r s : E → ℝ} {x : E} {L : Filter E} {m : ℕ}

theorem Moves.remove (h : Moves R A) (c : ∀ y∈A,(R y).ncard=m+1) :
    (∀ y∈A,IsLeast (R y) (lowest R y)) ∧ LocalMap (lowest R) A ∧
      Moves (rest R) A ∧ ∀ y∈A,(rest R y).ncard=m := by
  have p : ∀ y∈A,(R y).Nonempty := by
    intro y e
    exact (ncard_pos (h _ e).1).mp (by rw [c y e];omega)
  refine ⟨h.minimal p,h.lowest_extension p,fun y e => (h _ e).rest (p _ e),?_⟩
  intro y e
  rw [rest,ncard_sdiff_singleton_of_mem (h.minimal p y e).1,c y e,Nat.add_sub_cancel]

def Marks (R : E → Set ℝ) (B : Set (E × ℝ)) :=
  UniformOn (fun z : E × ℝ => z.2∈R z.1) B

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem rest_in_strip (p : ∀ y∈A,IsLeast (R y) (lowest R y))
    (w : ∀ y∈A,R y ⊆ Ioo (r y) (s y)) :
    ∀ y∈A,rest R y ⊆ Ioo (lowest R y) (s y) := by
  intro y e t k
  exact ⟨lt_of_le_of_ne ((p y e).2 k.1) (Ne.symm k.2),(w y e k.1).2⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.Tracks.count
#print axioms ClosedSimilarity.Preparation.Moves.count
#print axioms ClosedSimilarity.Preparation.finite_least
#print axioms ClosedSimilarity.Preparation.lowest_image
#print axioms ClosedSimilarity.Preparation.rest_image
#print axioms ClosedSimilarity.Preparation.Moves.minimal
#print axioms ClosedSimilarity.Preparation.Moves.lowest_extension
#print axioms ClosedSimilarity.Preparation.Tracks.rest
#print axioms ClosedSimilarity.Preparation.Moves.remove
#print axioms ClosedSimilarity.Preparation.rest_in_strip
