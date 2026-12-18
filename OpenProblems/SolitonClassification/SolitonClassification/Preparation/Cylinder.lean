import SolitonClassification.Preparation.Strips

/-! # A finite disjoint partition of the cylinder -/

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

theorem stack_aux (h : Box n A) (v : Moves R A)
    (l : LocalMap r A) (u : LocalMap s A) (d : ∀ x∈A,r x<s x)
    (w : ∀ y∈A,R y ⊆ Ioo (r y) (s y)) (c : ∀ y∈A,(R y).ncard=m) :
    Tiles (fun B => Box (n+1) B ∧ Marks R B) (strip A r s) := by
  induction m generalizing R r with
  | zero =>
    refine Tiles.one ⟨h.gap l u d,?_⟩
    have k (z : E × ℝ) (b : z∈strip A r s) : z.2∉R z.1 := by
      rw [(ncard_eq_zero (v _ b.1).1).mp (c _ b.1)]
      exact notMem_empty _
    exact fun _ i _ j => iff_of_false (k _ i) (k _ j)
  | succ m ih =>
    obtain ⟨p,e,g,t⟩ := v.remove c
    exact stack_step h l w p e
      (ih g e (fun _ i => (w _ i (p _ i).1).2) (rest_in_strip p w) t)

/-- A finite disjoint partition into analytic sections and open strips. -/
theorem stack (h : Box n A) (v : Moves R A) {a b : ℝ} (d : a<b)
    (w : ∀ y∈A,R y ⊆ Ioo a b) :
    Tiles (fun B => Box (n+1) B ∧ Marks R B) (A ×ˢ Ioo a b) := by
  obtain ⟨x,k⟩ := h.nonempty
  exact stack_aux h v (LocalMap.const A a) (LocalMap.const A b)
    (fun _ _ => d) w (v.count h.connected k)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

variable {S : Finset (E → Polynomial ℝ)} {A : Set E}

def Labelled (S : Finset (E → Polynomial ℝ)) (B : Set (E × ℝ)) :=
  ∀ q∈S,UniformOn (Zeros (evalAt q)) B

theorem slices (d : a<b) (h : Box n A)
    (u : ∀ x∈A,Control (bundle S a b) S a b x (𝓝[A] x)) :
    Tiles (fun B => Box (n+1) B ∧ Labelled S B) (A ×ˢ Ioo a b) := by
  have v : Moves (between (bundle S a b) a b) A := fun _ i => (u _ i).tracks
  exact (stack h v d (fun _ _ _ i => i.1)).mono fun _ e f =>
    ⟨f.1,bundle_status u e f.1.connected f.2⟩

theorem laminate (d : a<b) (h : Tiles (fun B => Box n B ∧
    ∀ x∈B,Control (bundle S a b) S a b x (𝓝[B] x)) A) :
    Tiles (fun B => Box (n+1) B ∧ Labelled S B) (A ×ˢ Ioo a b) :=
  h.lift_prod _ (fun _ _ z => slices d z.1 z.2)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

/-- The induction hypothesis required in the base space. It gives
control at every point of every part of a finite tiling covering K. -/
def Adapt (n : ℕ) (K : Set E) :=
  ∀ B : E → Filter E → Prop,(∀ o∈K,After o B) →
    ∃ U : Set E,K ⊆ U ∧ Tiles (fun A => Box n A ∧ ∀ x∈A,B x (𝓝[A] x)) U

theorem cylinder [FiniteDimensional ℝ E] {K : Set E}
    {S : Finset (E → Polynomial ℝ)} (h : Adapt n K) (d : a<b)
    (p : ∀ x∈K,∀ q∈S,Family x q)
    (v : ∀ x∈K,∀ᶠ y in 𝓝 x,∀ q∈S,q y≠0) :
    ∃ U : Set E,K ⊆ U ∧ Tiles (fun B => Box (n+1) B ∧ Labelled S B) (U ×ˢ Ioo a b) := by
  obtain ⟨U,k,e⟩ := h _ (fun x j => bundle_control (p x j) (v x j) a b)
  exact ⟨U,k,laminate d e⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.stack_aux
#print axioms ClosedSimilarity.Preparation.stack
#print axioms ClosedSimilarity.Preparation.slices
#print axioms ClosedSimilarity.Preparation.laminate
#print axioms ClosedSimilarity.Preparation.cylinder
