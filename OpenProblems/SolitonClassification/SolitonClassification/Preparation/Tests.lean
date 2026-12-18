import SolitonClassification.Preparation.Reduction

/-! # Finite analytic tests on the base -/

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

/-- The vanishing status of a real-valued function at the distinguished
point is preserved along a given filter. -/
def Same (φ : E → ℝ) (x : E) (L : Filter E) := ∀ᶠ y in L,φ x=0 ↔ φ y=0

/-- A property holds near the base point, subject to finitely many
tests of vanishing of real analytic functions. The filter need not
itself be the neighbourhood filter of any analytic set. -/
def After (o : E) (B : E → Filter E → Prop) :=
  ∃ S : Set (E → ℝ),S.Finite ∧ (∀ φ∈S,AnalyticAt ℝ φ o) ∧
    ∀ᶠ x in 𝓝 o,∀ L : Filter E,L≤𝓝 x → (∀ φ∈S,Same φ x L) → B x L

variable {B D : E → Filter E → Prop}

theorem After.mono (b : After o B) (j : ∀ x L,L≤𝓝 x → B x L → D x L) :
    After o D := by
  obtain ⟨S,i,a,r⟩ := b
  exact ⟨S,i,a,r.mono fun x h L l e => j x L l (h L l e)⟩

theorem After.and (b : After o B) (d : After o D) : After o (fun x L => B x L ∧ D x L) := by
  obtain ⟨S,i,a,r⟩ := b
  obtain ⟨T,j,c,k⟩ := d
  refine ⟨S ∪ T,i.union j,fun φ h => h.elim (a φ) (c φ),?_⟩
  filter_upwards [r,k] with x h f L l e
  exact ⟨h L l fun φ t => e φ (.inl t),f L l fun φ t => e φ (.inr t)⟩

theorem after_near {B : E → Prop} (b : ∀ᶠ x in 𝓝 o,B x) :
    After o (fun x _ => B x) :=
  ⟨∅,finite_empty,by simp,b.mono fun _ h _ _ _ => h⟩

theorem after_test {φ : E → ℝ} (h : AnalyticAt ℝ φ o) : After o (Same φ) :=
  ⟨{φ},finite_singleton _,by simpa using h,
    Eventually.of_forall fun _ _ _ e => e φ (mem_singleton _)⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

theorem after_finite {I : Type} {S : Set I} (i : S.Finite)
    {D : I → E → Filter E → Prop} (a : ∀ j∈S,After o (D j)) :
    After o (fun x L => ∀ j∈S,D j x L) := by
  induction S,i using Set.Finite.induction_on with
  | empty => simpa using (after_near (o:=o) (B:=fun _ => True) (Eventually.of_forall fun _ => trivial))
  | @insert j S _ u ih =>
    have b := ih (fun k e => a k (mem_insert_of_mem _ e))
    refine ((a j (mem_insert _ _)).and b).mono ?_
    intro x L _ h k w
    rcases w with (rfl|w)
    · exact h.1
    · exact h.2 k w

theorem after_range {D : ℕ → E → Filter E → Prop} (a : ∀ j,After o (D j)) (m : ℕ) :
    After o (fun x L => ∀ j < m,D j x L) := by
  simpa only [Finset.mem_coe,Finset.mem_range] using
    after_finite (D:=D) (Finset.range m).finite_toSet (fun j _ => a j)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

theorem Family.joint (p : Family o P) :
    ∀ᶠ x in 𝓝 o,∀ t,AnalyticAt ℝ (evalAt P) (x,t) := by
  obtain ⟨m,d⟩ := p.bounded
  have v : ∀ᶠ x in 𝓝 o,∀ i∈Finset.range (m+1),AnalyticAt ℝ (fun y => (P y).coeff i) x :=
    (eventually_all_finset _).mpr fun i _ => (p.analytic i).eventually_analyticAt
  filter_upwards [v] with x h t
  let H (i : ℕ) (z : E × ℝ) := (P z.1).coeff i * z.2^i
  have a : evalAt P=fun z => ∑ i∈Finset.range (m+1),H i z :=
    funext fun z => eval_eq_sum_range' (Nat.lt_succ_of_le (d z.1)) z.2
  rw [a]
  apply analytic_sum (H:=H)
  intro i k
  have u : AnalyticAt ℝ (@Prod.fst E ℝ) (x,t) := contDiff_fst.contDiffAt.analyticAt
  have w : AnalyticAt ℝ (@Prod.snd E ℝ) (x,t) := contDiff_snd.contDiffAt.analyticAt
  exact ((h i k).comp u).mul (w.pow i)

theorem Family.regular (p : Family o P) :
    After o (fun x _ => ∀ t,AnalyticAt ℝ (evalAt P) (x,t)) :=
  after_near p.joint

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Bound.zero_iff (d : Bound P m) (x : E) :
    P x=0 ↔ ∀ i<m+1,(P x).coeff i=0 := by
  refine ⟨fun e _ _ => by rw [e,coeff_zero],fun h => ?_⟩
  ext i
  rw [coeff_zero]
  rcases lt_or_ge i (m+1) with k|k
  · exact h i k
  · exact d.off x k

theorem Family.zero_test (p : Family o P) : After o (fun x L => ∀ᶠ y in L,P x=0 ↔ P y=0) := by
  obtain ⟨m,d⟩ := p.bounded
  have b := after_range (D:=fun i => Same (fun y => (P y).coeff i))
    (fun i => after_test (p.analytic i)) (m+1)
  refine b.mono ?_
  intro x L _ h
  have v : ∀ᶠ y in L,∀ i∈Finset.range (m+1),(P x).coeff i=0 ↔ (P y).coeff i=0 :=
    (eventually_all_finset _).mpr fun i k => h i (Finset.mem_range.mp k)
  filter_upwards [v] with y hy
  simp only [Finset.mem_range] at hy
  rw [d.zero_iff x,d.zero_iff y]
  exact ⟨fun a i k => (hy i k).mp (a i k),fun a i k => (hy i k).mpr (a i k)⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.After.mono
#print axioms ClosedSimilarity.Preparation.After.and
#print axioms ClosedSimilarity.Preparation.after_near
#print axioms ClosedSimilarity.Preparation.after_test
#print axioms ClosedSimilarity.Preparation.after_finite
#print axioms ClosedSimilarity.Preparation.after_range
#print axioms ClosedSimilarity.Preparation.Family.joint
#print axioms ClosedSimilarity.Preparation.Family.regular
#print axioms ClosedSimilarity.Preparation.Bound.zero_iff
#print axioms ClosedSimilarity.Preparation.Family.zero_test
