import SolitonClassification.Preparation.Tests

/-! # Continuing common roots by induction on the degree -/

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

omit [NormedSpace ℝ E] in
theorem shifted_derivative (P : E → Polynomial ℝ) (x : E) (t : ℝ) :
    HasFDerivAt (fun v => evalAt P (x+(0:E),t+v))
      ((derivative (P x)).eval t • (1 : Op ℝ)) 0 := by
  have w := ((P x).hasDerivAt (t+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
  simp only [add_zero,mul_one,Function.comp_def] at w
  have e : ContinuousLinearMap.toSpanSingleton ℝ ((derivative (P x)).eval t)=
      (derivative (P x)).eval t • (1 : Op ℝ) := by
    apply ContinuousLinearMap.ext;intro u;exact mul_comm _ _
  rw [add_zero,← e]
  exact w.hasFDerivAt

theorem analytic_translate {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} (a : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun z => f (x+z)) 0 := by
  have b : AnalyticAt ℝ f (x+0) := by simpa using a
  exact b.comp (analyticAt_const.add analyticAt_id)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

theorem simple_branch [FiniteDimensional ℝ E]
    (a : AnalyticAt ℝ (evalAt P) (x,t))
    (z : (P x).eval t=0) (d : (derivative (P x)).eval t≠0) :
    ∃ g : E → ℝ,AnalyticAt ℝ g x ∧ g x=t ∧ ∀ᶠ y in 𝓝 x,(P y).eval (g y)=0 := by
  obtain ⟨w,u,b,j,_⟩ := implicit_vector (analytic_translate a)
    (by rw [add_zero];exact z) (shifted_derivative P x t) (smul_bijective d isUnit_one)
  have h : AnalyticAt ℝ (fun y => y-x) x := analyticAt_id.sub analyticAt_const
  have l : AnalyticAt ℝ w (x-x) := by simpa using b
  have r : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using h.continuousAt.tendsto
  refine ⟨fun y => t+w (y-x),analyticAt_const.add (l.comp (f:=fun y => y-x) h),by simp [u],?_⟩
  filter_upwards [r.eventually j] with y e
  change (P (x+(y-x))).eval (t+w (y-x))=0 at e
  rw [add_sub_cancel] at e
  exact e

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

/-- A common root continues by a function analytic on the ambient
space, with the two equations imposed only along the chosen filter. -/
def Branch (P Q : E → Polynomial ℝ) (x : E) (L : Filter E) (t : ℝ) :=
  ∃ g : E → ℝ,AnalyticAt ℝ g x ∧ g x=t ∧
    ∀ᶠ y in L,(P y).eval (g y)=0 ∧ (Q y).eval (g y)=0

def Selects (P Q : E → Polynomial ℝ) (x : E) (L : Filter E) :=
  P x≠0 → ∀ t,(P x).eval t=0 → (Q x).eval t=0 → Branch P Q x L t

variable {L : Filter E}

theorem Branch.transfer {A B : E → Polynomial ℝ}
    (b : Branch A B x L t) (j : ∀ᶠ y in L,∀ s,(A y).eval s=0 → (B y).eval s=0 →
      (P y).eval s=0 ∧ (Q y).eval s=0) : Branch P Q x L t := by
  obtain ⟨g,a,v,k⟩ := b
  exact ⟨g,a,v,(k.and j).mono fun _ e => e.2 _ e.1.1 e.1.2⟩

theorem Branch.forget {A : E → Polynomial ℝ}
    (b : Branch A (simultaneous P Q) x L t) : Branch P Q x L t :=
  b.transfer (Eventually.of_forall fun _ _ _ w => simultaneous_iff.mp w)

theorem selects_lower {i : ℕ} (h : Selects (drop P i) Q x L)
    (z : (P x).coeff i=0) (l : Same (fun y => (P y).coeff i) x L)
    (p : P x≠0) (e : (P x).eval t=0) (w : (Q x).eval t=0) : Branch P Q x L t := by
  have g := drop_eq z
  refine (h (g.symm ▸ p) t (by rw [g];exact e) w).transfer ?_
  filter_upwards [l] with y a s f v
  rw [drop_eq (P:=P) (a.mp z)] at f
  exact ⟨f,v⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

/-- Descend in the degree of the first polynomial only. At a critical
root, differentiate and retain both equations. Otherwise use a reduced
second equation, or the ordinary implicit function theorem. -/
theorem selector [FiniteDimensional ℝ E] (p : Family o P) (q : Family o Q)
    (d : Bound P n) : After o (Selects P Q) := by
  induction n generalizing P Q with
  | zero =>
    refine (after_near (o:=o) (B:=fun _ => True) (Eventually.of_forall fun _ => trivial)).mono ?_
    exact fun _ _ _ _ h t e => (never d h t e).elim
  | succ m ih =>
    obtain ⟨R,r,b,u⟩ := reduce_degree p q d
    have f := ih (p.drop (m+1)) q d.clip
    have k := ih p.diff (p.both q) d.diff
    have g := ih r p b
    have w := after_test (p.analytic (m+1))
    refine (f.and (k.and (g.and (w.and (r.zero_test.and p.regular))))).mono ?_
    rintro x L j ⟨F,K,G,W,U,A⟩ h t e a
    by_cases z : (P x).coeff (m+1)=0
    · exact selects_lower F z W h e a
    by_cases c : (derivative (P x)).eval t=0
    · exact (K (diff_ne z) t c (simultaneous_iff.mpr ⟨e,a⟩)).forget
    have v : ∀ᶠ y in L,(P y).coeff (m+1)≠0 := W.mono fun _ i => mt i.mpr z
    by_cases H : R x=0
    · obtain ⟨m0,T,I,O⟩ := simple_branch (A t) e c
      refine ⟨m0,T,I,?_⟩
      filter_upwards [O.filter_mono j,v,U] with y D B C
      exact ⟨D,(u y _ B D).mp (by rw [C.mp H,eval_zero])⟩
    · refine (G H t ((u x t z e).mpr a) e).transfer ?_
      filter_upwards [v] with y l s D B
      exact ⟨B,(u y s l B).mp D⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.shifted_derivative
#print axioms ClosedSimilarity.Preparation.analytic_translate
#print axioms ClosedSimilarity.Preparation.simple_branch
#print axioms ClosedSimilarity.Preparation.Branch.transfer
#print axioms ClosedSimilarity.Preparation.Branch.forget
#print axioms ClosedSimilarity.Preparation.selects_lower
#print axioms ClosedSimilarity.Preparation.selector
