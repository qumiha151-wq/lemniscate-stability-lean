import SolitonClassification.Preparation.Lowest

/-! # One step in the vertical partition -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E : Type} {A : Set E} {r s t : E → ℝ}

theorem split_strip (m : ∀ x∈A,t x∈Ioo (r x) (s x)) :
    strip A r s=strip A r t ∪ (sheet A t ∪ strip A t s) := by
  ext z
  constructor
  · rintro ⟨a,b,c⟩
    rcases lt_trichotomy z.2 (t z.1) with w|w|w
    · exact .inl ⟨a,b,w⟩
    · exact .inr (.inl ⟨a,w⟩)
    · exact .inr (.inr ⟨a,w,c⟩)
  · rintro (⟨a,b,c⟩|⟨a,b⟩|⟨a,b,c⟩)
    · exact ⟨a,b,c.trans (m _ a).2⟩
    · exact ⟨a,b.symm ▸ m _ a⟩
    · exact ⟨a,(m _ a).1.trans b,c⟩

theorem sheet_upper (A : Set E) (t s : E → ℝ) :
    Disjoint (sheet A t) (strip A t s) :=
  disjoint_left.mpr fun _ h k => k.2.1.ne' h.2

theorem lower_other (A : Set E) (r t s : E → ℝ) :
    Disjoint (strip A r t) (sheet A t ∪ strip A t s) := by
  apply disjoint_left.mpr
  rintro z h (j|j)
  · exact h.2.2.ne j.2
  · exact h.2.2.not_ge j.2.1.le

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E : Type} {A : Set E} {B : Set (E × ℝ)} {R : E → Set ℝ} {r s : E → ℝ}

theorem least_gap (v : ∀ y∈A,IsLeast (R y) (lowest R y)) (r : E → ℝ) :
    Marks R (strip A r (lowest R)) := by
  have k (z : E × ℝ) (e : z∈strip A r (lowest R)) : z.2∉R z.1 :=
    fun q => e.2.2.not_ge ((v _ e.1).2 q)
  exact fun _ a _ b => iff_of_false (k _ a) (k _ b)

theorem least_sheet (v : ∀ y∈A,IsLeast (R y) (lowest R y)) :
    Marks R (sheet A (lowest R)) := by
  have k (z : E × ℝ) (e : z∈sheet A (lowest R)) : z.2∈R z.1 :=
    e.2.symm ▸ (v _ e.1).1
  exact fun _ a _ b => iff_of_true (k _ a) (k _ b)

theorem least_upper (e : B ⊆ strip A (lowest R) s) (v : Marks (rest R) B) :
    Marks R B := by
  have k (z : E × ℝ) (j : z∈B) : z.2∈rest R z.1 ↔ z.2∈R z.1 :=
    and_iff_left (show z.2∉{lowest R z.1} from (e j).2.1.ne')
  exact fun x a y b => (k x a).symm.trans ((v x a y b).trans (k y b))

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {A : Set E} {R : E → Set ℝ} {r s : E → ℝ} {x : E} {L : Filter E} {m : ℕ}

/-- At each step take the bottom section, the strip below it, and
the entire remaining stack. -/
theorem stack_step (h : Box n A) (l : LocalMap r A)
    (w : ∀ y∈A,R y ⊆ Ioo (r y) (s y))
    (v : ∀ y∈A,IsLeast (R y) (lowest R y)) (e : LocalMap (lowest R) A)
    (j : Tiles (fun B => Box (n+1) B ∧ Marks (rest R) B) (strip A (lowest R) s)) :
    Tiles (fun B => Box (n+1) B ∧ Marks R B) (strip A r s) := by
  have u : ∀ y∈A,lowest R y∈Ioo (r y) (s y) := fun _ b => w _ b (v _ b).1
  rw [split_strip u]
  refine Tiles.on_or (Tiles.one ⟨h.gap l e (fun _ b => (u _ b).1),least_gap v r⟩)
    (Tiles.on_or (Tiles.one ⟨(h.sheet e).mono (Nat.le_succ _),least_sheet v⟩)
      ?_ (sheet_upper _ _ _)) (lower_other _ _ _ _)
  exact j.mono fun _ sub z => ⟨z.1,least_upper sub z.2⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.split_strip
#print axioms ClosedSimilarity.Preparation.sheet_upper
#print axioms ClosedSimilarity.Preparation.lower_other
#print axioms ClosedSimilarity.Preparation.least_gap
#print axioms ClosedSimilarity.Preparation.least_sheet
#print axioms ClosedSimilarity.Preparation.least_upper
#print axioms ClosedSimilarity.Preparation.stack_step
