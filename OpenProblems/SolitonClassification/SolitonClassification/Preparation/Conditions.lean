import SolitonClassification.Preparation.Tracking

/-! # Marking a finite set of auxiliary equations -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

variable {S : Finset (E → Polynomial ℝ)}

theorem family_prod (p : ∀ q∈S,Family o q) : Family o (fun y => ∏ q∈S,q y) := by
  have w : Family o (∏ q∈S,q) := Finset.prod_induction id (Family o)
    (fun _ _ h k => h.mul k) (const_family 1) p
  simpa only [←Finset.prod_apply] using w

def mark (P : E → Polynomial ℝ) (a b : ℝ) (x : E) :=
  (X-C a)*(X-C b)*P x

theorem Family.marked (h : Family o P) (a b : ℝ) : Family o (mark P a b) :=
  (const_family _).mul h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem marked_ne (h : P x≠0) (a b : ℝ) : mark P a b x≠0 :=
  mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem marked_interior (k : t∈Ioo a b) :
    (mark P a b x).eval t=0 ↔ (P x).eval t=0 := by
  simp only [mark,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,
    sub_ne_zero.mpr k.1.ne',sub_ne_zero.mpr k.2.ne,false_or]

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

/-- The auxiliary equations need not have finite fibres. Only the
polynomial whose roots are to be followed must be nonzero. -/
structure Control (P : E → Polynomial ℝ) (S : Set (E → Polynomial ℝ))
    (a b : ℝ) (x : E) (L : Filter E) : Prop where
  tracks : Tracks (between P a b) x L
  nz : P x≠0
  single : Isolates P x L
  test : ∀ q∈S,Selects P q x L ∧ ∀ t,AnalyticAt ℝ (evalAt q) (x,t)

theorem control [FiniteDimensional ℝ E] {S : Set (E → Polynomial ℝ)}
    (f : S.Finite) (u : ∀ q∈S,Family o q) (p : Family o P)
    (a b : ℝ) (A : ∀ y,(P y).eval a=0) (B : ∀ y,(P y).eval b=0)
    (v : ∀ᶠ x in 𝓝 o,P x≠0) : After o (Control P S a b) := by
  obtain ⟨_,d⟩ := p.bounded
  have r := after_finite (D:=fun q x L =>
    Selects P q x L ∧ ∀ t,AnalyticAt ℝ (evalAt q) (x,t)) f
      (fun q e => (selector p (u q e) d).and (u q e).regular)
  refine (r.and ((after_near v).and ((isolate p d).and (p.regular.and (selector p p d))))).mono ?_
  rintro x L j ⟨K,N,H,V,w⟩
  exact ⟨track j N H V A B w,N,H,K⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

/-- Constancy of a predicate, with no regularity required. -/
def UniformOn {X : Type} (D : X → Prop) (A : Set X) :=
  ∀ x∈A,∀ y∈A,D x ↔ D y

def Zeros {X : Type} (f : X → ℝ) := fun x => f x=0

def Tests {X : Type} (S : Set (X → ℝ)) (A : Set X) :=
  ∀ f∈S,UniformOn (Zeros f) A

theorem uniform_local {X : Type} [TopologicalSpace X] {A : Set X}
    {D : X → Prop} (h : IsPreconnected A)
    (w : ∀ x∈A,∀ᶠ y in 𝓝[A] x,D x ↔ D y) : UniformOn D A :=
  fun _ e _ r => h.induction₂ (fun x y => D x ↔ D y) w
    (fun _ _ _ _ _ _ i j => i.trans j) (fun _ _ _ _ i => i.symm) e r

theorem UniformOn.and {X : Type} {A : Set X} {D F : X → Prop}
    (d : UniformOn D A) (f : UniformOn F A) : UniformOn (fun x => D x ∧ F x) A :=
  fun _ e _ r => and_congr (d _ e _ r) (f _ e _ r)

theorem UniformOn.neg {X : Type} {A : Set X} {D : X → Prop}
    (d : UniformOn D A) : UniformOn (fun x => ¬D x) A :=
  fun _ e _ r => not_congr (d _ e _ r)

theorem UniformOn.subset {X : Type} {A B : Set X} {D : X → Prop}
    (d : UniformOn D A) (s : B ⊆ A) : UniformOn D B :=
  fun _ e _ r => d _ (s e) _ (s r)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

/-- The zero test determines the strict signs on connected sets. -/
theorem UniformOn.negative {X : Type} [TopologicalSpace X] {A : Set X}
    {f : X → ℝ} (z : UniformOn (Zeros f) A) (h : IsPreconnected A)
    (c : ContinuousOn f A) : UniformOn (fun x => f x<0) A := by
  have e {x y : X} (i : x∈A) (j : y∈A) (b : f x<0) : f y<0 := by
    by_contra! a
    obtain ⟨u,l,r⟩ := h.intermediate_value i j c (show (0:ℝ)∈Icc (f x) (f y) from ⟨b.le,a⟩)
    exact b.ne ((z u l x i).mp r)
  exact fun _ i _ j => ⟨e i j,e j i⟩

theorem UniformOn.positive {X : Type} [TopologicalSpace X] {A : Set X}
    {f : X → ℝ} (z : UniformOn (Zeros f) A) (h : IsPreconnected A)
    (c : ContinuousOn f A) : UniformOn (fun x => 0<f x) A := by
  have b : UniformOn (Zeros (fun x => -f x)) A := by simpa [UniformOn,Zeros] using z
  simpa only [Pi.neg_apply,neg_lt_zero] using b.negative h c.neg

theorem After.restrict {B : E → Filter E → Prop} (w : After o B) :
    ∃ S : Set (E → ℝ),S.Finite ∧ (∀ f∈S,AnalyticAt ℝ f o) ∧
      ∀ᶠ x in 𝓝 o,∀ A : Set E,x∈A → Tests S A → B x (𝓝[A] x) := by
  obtain ⟨S,u,v,c⟩ := w
  refine ⟨S,u,v,?_⟩
  filter_upwards [c] with x h A e z
  exact h _ nhdsWithin_le_nhds fun f k =>
    (eventually_mem_nhdsWithin).mono fun y r => z f k x e y r

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.family_prod
#print axioms ClosedSimilarity.Preparation.Family.marked
#print axioms ClosedSimilarity.Preparation.marked_ne
#print axioms ClosedSimilarity.Preparation.marked_interior
#print axioms ClosedSimilarity.Preparation.control
#print axioms ClosedSimilarity.Preparation.uniform_local
#print axioms ClosedSimilarity.Preparation.UniformOn.and
#print axioms ClosedSimilarity.Preparation.UniformOn.neg
#print axioms ClosedSimilarity.Preparation.UniformOn.subset
#print axioms ClosedSimilarity.Preparation.UniformOn.negative
#print axioms ClosedSimilarity.Preparation.UniformOn.positive
#print axioms ClosedSimilarity.Preparation.After.restrict
