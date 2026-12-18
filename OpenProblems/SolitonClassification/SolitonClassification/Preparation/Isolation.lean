import SolitonClassification.Preparation.Branches

/-! # Excluding splitting by Rolle's theorem -/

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

/-- Uniform isolation of roots on the selected piece of the base. -/
def UniqueNear (P : E → Polynomial ℝ) (L : Filter E) (t : ℝ) :=
  ∃ δ > 0,∀ᶠ y in L,∀ v∈ball t δ,∀ w∈ball t δ,
    (P y).eval v=0 → (P y).eval w=0 → v=w

def Isolates (P : E → Polynomial ℝ) (x : E) (L : Filter E) :=
  P x≠0 → ∀ t,(P x).eval t=0 → UniqueNear P L t

theorem rolle {p : Polynomial ℝ} {v w δ : ℝ} (a : v∈ball t δ) (b : w∈ball t δ)
    (h : p.eval v=0) (k : p.eval w=0) (d : v≠w) :
    ∃ s∈ball t δ,s≠v ∧ (derivative p).eval s=0 := by
  rw [Real.ball_eq_Ioo] at a b ⊢
  rcases d.lt_or_gt with i|i
  · obtain ⟨s,e,l⟩ := exists_hasDerivAt_eq_zero i p.continuous.continuousOn
      (h.trans k.symm) (fun x _ => p.hasDerivAt x)
    exact ⟨s,⟨a.1.trans e.1,e.2.trans b.2⟩,e.1.ne',l⟩
  · obtain ⟨s,e,l⟩ := exists_hasDerivAt_eq_zero i p.continuous.continuousOn
      (k.trans h.symm) (fun x _ => p.hasDerivAt x)
    exact ⟨s,⟨b.1.trans e.1,e.2.trans a.2⟩,e.2.ne,l⟩

theorem unique_regular {L : Filter E} (j : L≤𝓝 x)
    (a : AnalyticAt ℝ (evalAt (fun y => derivative (P y))) (x,t))
    (d : (derivative (P x)).eval t≠0) : UniqueNear P L t := by
  have b := a.continuousAt.eventually_ne (y:=0) d
  rw [nhds_prod_eq] at b
  obtain ⟨U,u,V,v,e⟩ := mem_prod_iff.mp b
  obtain ⟨δ,f,g⟩ := Metric.mem_nhds_iff.mp v
  refine ⟨δ,f,?_⟩
  filter_upwards [j u] with y h r k s w D B
  by_contra N
  obtain ⟨i,p,_,m⟩ := rolle k w D B N
  exact e (a:=(y,i)) ⟨h,g p⟩ m

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

/-- If a critical root persists and no other critical point can
approach, then the root cannot split. This avoids multiplicity counts. -/
theorem unique_multiple {L : Filter E} (j : L≤𝓝 x)
    (a : UniqueNear (fun y => derivative (P y)) L t)
    (b : Branch (fun y => derivative (P y)) P x L t) : UniqueNear P L t := by
  obtain ⟨δ,p,w⟩ := a
  obtain ⟨g,h,k,u⟩ := b
  have v : ∀ᶠ y in L,g y∈ball t δ :=
    (h.continuousAt.eventually (k.symm ▸ ball_mem_nhds t p)).filter_mono j
  refine ⟨δ,p,?_⟩
  filter_upwards [w,u,v] with y H J V
  have c : ∀ z∈ball t δ,(P y).eval z=0 → g y=z := by
    intro z i D
    by_contra N
    obtain ⟨s,e,a,r⟩ := rolle V i J.2 D N
    exact a (H s e _ V r J.1)
  exact fun r e s f D B => (c r e D).symm.trans (c s f B)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem isolates_lower {L : Filter E} {i : ℕ} (h : Isolates (drop P i) x L)
    (z : (P x).coeff i=0) (l : Same (fun y => (P y).coeff i) x L)
    (p : P x≠0) (e : (P x).eval t=0) : UniqueNear P L t := by
  have g := drop_eq z
  obtain ⟨δ,a,b⟩ := h (g.symm ▸ p) t (by rw [g];exact e)
  refine ⟨δ,a,?_⟩
  filter_upwards [b,l] with y H v
  rw [drop_eq (P:=P) (v.mp z)] at H
  exact H

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

theorem isolate [FiniteDimensional ℝ E] (p : Family o P) (d : Bound P n) :
    After o (Isolates P) := by
  induction n generalizing P with
  | zero =>
    refine (after_near (o:=o) (B:=fun _ => True) (Eventually.of_forall fun _ => trivial)).mono ?_
    exact fun _ _ _ _ h t e => (never d h t e).elim
  | succ m ih =>
    have f := ih (p.drop (m+1)) d.clip
    have k := ih p.diff d.diff
    have g := selector p.diff p d.diff
    have w := after_test (p.analytic (m+1))
    refine (f.and (k.and (g.and (w.and p.diff.regular)))).mono ?_
    rintro x L j ⟨F,K,G,W,A⟩ h t e
    by_cases z : (P x).coeff (m+1)=0
    · exact isolates_lower F z W h e
    by_cases c : (derivative (P x)).eval t=0
    · exact unique_multiple j (K (diff_ne z) t c) (G (diff_ne z) t c e)
    · exact unique_regular j (A t) c

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.rolle
#print axioms ClosedSimilarity.Preparation.unique_regular
#print axioms ClosedSimilarity.Preparation.unique_multiple
#print axioms ClosedSimilarity.Preparation.isolates_lower
#print axioms ClosedSimilarity.Preparation.isolate
