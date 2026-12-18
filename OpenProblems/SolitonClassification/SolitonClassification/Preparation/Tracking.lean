import SolitonClassification.Preparation.Continuations

/-! # Compactness excludes the arrival of new roots -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

omit [NormedSpace ℝ E] in
theorem exclude_endpoint (j : L≤𝓝 x) (k : UniqueNear P L t)
    (h : ∀ y,(P y).eval t=0) (w : t∉Ioo a b) :
    ∀ᶠ z in L ×ˢ 𝓝 t,z.2∉between P a b z.1 := by
  have v := k.match (f:=fun _ => t) j continuousAt_const rfl (Eventually.of_forall h)
  exact v.mono fun _ e p => w ((e p.2).symm ▸ p.1)

theorem exclude_regular (j : L≤𝓝 x) (a b : ℝ)
    (c : AnalyticAt ℝ (evalAt P) (x,t)) (h : (P x).eval t≠0) :
    ∀ᶠ z in L ×ˢ 𝓝 t,z.2∉between P a b z.1 := by
  have u := c.continuousAt.eventually_ne (y:=0) h
  rw [nhds_prod_eq] at u
  exact (u.filter_mono (Filter.prod_mono j le_rfl)).mono fun _ e p => e p.2

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

theorem no_new_roots (j : L≤𝓝 x) (z : P x≠0) (k : Isolates P x L)
    (c : ∀ t,AnalyticAt ℝ (evalAt P) (x,t))
    (A : ∀ y,(P y).eval a=0) (B : ∀ y,(P y).eval b=0)
    (d : ∀ t∈between P a b x,AnalyticAt ℝ (g t) x ∧ g t x=t)
    (w : ∀ᶠ y in L,∀ t∈between P a b x,g t y∈between P a b y) :
    ∀ᶠ y in L,between P a b y ⊆ (fun t => g t y) '' between P a b x := by
  let U (y : E) (s : ℝ) := s∈between P a b y → s∈(fun t => g t y) '' between P a b x
  have r : ∀ᶠ y in L,∀ t∈Icc a b,U y t := by
    apply tube isCompact_Icc
    intro t h
    rcases h.1.eq_or_lt with i|i
    · subst t
      exact (exclude_endpoint j (k z a (A x)) A (left_notMem_Ioo (b:=b))).mono
        fun _ l v => (l v).elim
    rcases h.2.eq_or_lt with q|q
    · subst t
      exact (exclude_endpoint j (k z b (B x)) B (show b∉Ioo a b from right_notMem_Ioo)).mono
        fun _ l v => (l v).elim
    by_cases v : (P x).eval t=0
    · have u : t∈between P a b x := ⟨⟨i,q⟩,v⟩
      have m := (k z t v).match j (d t u).1.continuousAt (d t u).2
        (w.mono fun _ e => (e t u).2)
      exact m.mono fun _ f p => ⟨t,u,f p.2⟩
    · exact (exclude_regular j a b (c t) v).mono fun _ l v => (l v).elim
  exact r.mono fun _ e _ h => e _ (Ioo_subset_Icc_self h.1) h

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

theorem track (j : L≤𝓝 x) (z : P x≠0) (k : Isolates P x L)
    (c : ∀ t,AnalyticAt ℝ (evalAt P) (x,t))
    (A : ∀ y,(P y).eval a=0) (B : ∀ y,(P y).eval b=0)
    (s : Selects P P x L) : Tracks (between P a b) x L := by
  obtain ⟨g,d,w⟩ := persist z a b s j
  have f := finite_between a b z
  refine ⟨f,g,d,?_⟩
  filter_upwards [eventual_order f d j,w,no_new_roots j z k c A B d w] with y l r m
  exact ⟨l,Subset.antisymm (image_subset_iff.mpr r) m⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.exclude_endpoint
#print axioms ClosedSimilarity.Preparation.exclude_regular
#print axioms ClosedSimilarity.Preparation.no_new_roots
#print axioms ClosedSimilarity.Preparation.track
