import SolitonClassification.Preparation.Isolation

/-! # Local continuations and the order of roots -/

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

/-- Turn local control at every point of a compact fibre into one
eventual assertion for the entire fibre. -/
theorem tube {X : Type} {L : Filter X} {K : Set ℝ}
    {A : X → ℝ → Prop} (c : IsCompact K)
    (h : ∀ t∈K,∀ᶠ z in L ×ˢ 𝓝 t,A z.1 z.2) :
    ∀ᶠ y in L,∀ t∈K,A y t := by
  refine c.induction_on (p:=fun S => ∀ᶠ y in L,∀ t∈S,A y t)
    (Eventually.of_forall fun _ _ e => (notMem_empty _ e).elim) ?_ ?_ ?_
  · exact fun _ _ e w => w.mono fun _ a _ b => a _ (e b)
  · exact fun _ _ u v => (u.and v).mono fun _ a t w => w.elim (a.1 t) (a.2 t)
  · intro t j
    obtain ⟨u,i,v,b,k⟩ := eventually_prod_iff.mp (h _ j)
    exact ⟨{s | v s},mem_nhdsWithin_of_mem_nhds b,i.mono fun _ q _ l => k q l⟩

/-- The roots on the open interval. Both boundary points will also
be marked for purposes of excluding roots that enter the interval. -/
def between (P : E → Polynomial ℝ) (a b : ℝ) (x : E) :=
  {t | t∈Ioo a b ∧ (P x).eval t=0}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem finite_between (a b : ℝ) (z : P x≠0) : (between P a b x).Finite :=
  (finite_setOfPred_isRoot z).subset (fun _ k => k.2)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

/-- A finite ordered set moving locally by restrictions of analytic
functions. No global enumeration of its points is part of the data. -/
def Tracks (R : E → Set ℝ) (x : E) (L : Filter E) :=
  (R x).Finite ∧ ∃ g : ℝ → E → ℝ,(∀ t∈R x,AnalyticAt ℝ (g t) x ∧ g t x=t) ∧
    ∀ᶠ y in L,StrictMonoOn (fun s => g s y) (R x) ∧ (fun s => g s y) '' R x=R y

omit [NormedSpace ℝ E] in
theorem UniqueNear.match {f : E → ℝ} (u : UniqueNear P L t) (j : L≤𝓝 x)
    (k : ContinuousAt f x) (e : f x=t) (v : ∀ᶠ y in L,(P y).eval (f y)=0) :
    ∀ᶠ z in L ×ˢ 𝓝 t,(P z.1).eval z.2=0 → f z.1=z.2 := by
  obtain ⟨δ,h,r⟩ := u
  have l : ∀ᶠ y in L,f y∈ball t δ :=
    (k.eventually (e.symm ▸ ball_mem_nhds t h)).filter_mono j
  have b : ∀ᶠ s in 𝓝 t,s∈ball t δ := ball_mem_nhds _ h
  filter_upwards [((r.and l).and v).prod_mk b] with z a w
  exact a.1.1.1 _ a.1.1.2 _ a.2 a.1.2 w

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

theorem persist (z : P x≠0) (a b : ℝ) (k : Selects P P x L) (j : L≤𝓝 x) :
    ∃ g : ℝ → E → ℝ,(∀ t∈between P a b x,AnalyticAt ℝ (g t) x ∧ g t x=t) ∧
      ∀ᶠ y in L,∀ t∈between P a b x,g t y∈between P a b y := by
  have e (t : ℝ) (h : t∈between P a b x) :
      ∃ u : E → ℝ,(AnalyticAt ℝ u x ∧ u x=t) ∧ ∀ᶠ y in L,u y∈between P a b y := by
    obtain ⟨u,v,w,m⟩ := k z t h.2 h.2
    have i : u x∈Ioo a b := w.symm ▸ h.1
    have r := (v.continuousAt.eventually (isOpen_Ioo.mem_nhds i)).filter_mono j
    exact ⟨u,⟨v,w⟩,(r.and m).mono fun _ v => ⟨v.1,v.2.1⟩⟩
  choose! g r u using e
  exact ⟨g,r,(eventually_all_finite (finite_between a b z)).mpr u⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

theorem eventual_order {S : Set ℝ} (s : S.Finite)
    (c : ∀ t∈S,AnalyticAt ℝ (g t) x ∧ g t x=t) (j : L≤𝓝 x) :
    ∀ᶠ y in L,StrictMonoOn (fun t => g t y) S := by
  have e : ∀ᶠ y in 𝓝 x,∀ t∈S,∀ u∈S,t<u → g t y<g u y := by
    apply (eventually_all_finite s).mpr
    intro t h
    apply (eventually_all_finite s).mpr
    intro u k
    by_cases w : t<u
    · have b : g t x < g u x := by rw [(c t h).2,(c u k).2];exact w
      exact ((c t h).1.continuousAt.eventually_lt (c u k).1.continuousAt b).mono fun _ q _ => q
    · exact Eventually.of_forall fun _ v => (w v).elim
  exact (e.filter_mono j).mono fun _ H _ t _ u => H _ t _ u

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.tube
#print axioms ClosedSimilarity.Preparation.finite_between
#print axioms ClosedSimilarity.Preparation.UniqueNear.match
#print axioms ClosedSimilarity.Preparation.persist
#print axioms ClosedSimilarity.Preparation.eventual_order
