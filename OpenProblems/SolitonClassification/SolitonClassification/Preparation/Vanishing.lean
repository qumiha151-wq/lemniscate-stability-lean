import SolitonClassification.Preparation.Cylinder

/-! # Replacing analytic tests by polynomials near one point -/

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

theorem family_sum {I : Type} {S : Finset I} {u : I → E → Polynomial ℝ}
    (p : ∀ i∈S,Family o (u i)) : Family o (fun y => ∑ i∈S,u i y) := by
  have w : Family o (∑ i∈S,u i) := Finset.sum_induction u (Family o)
    (fun _ _ h k => h.add k) (const_family 0) p
  simpa only [←Finset.sum_apply] using w

/-- Only finitely many coefficients need to be analytic. -/
theorem Family.nearby (h : Family o P) : ∀ᶠ x in 𝓝 o,Family x P := by
  obtain ⟨m,d⟩ := h.bounded
  have v : ∀ᶠ x in 𝓝 o,∀ i∈Finset.range (m+1),AnalyticAt ℝ (fun y => (P y).coeff i) x :=
    (eventually_all_finset _).mpr fun i _ => (h.analytic i).eventually_analyticAt
  filter_upwards [v] with x e
  refine ⟨fun i => ?_,m,d⟩
  rcases le_or_gt i m with a|a
  · exact e _ (Finset.mem_range.mpr (Nat.lt_succ_of_le a))
  · have z : (fun y => (P y).coeff i)=(fun _ => 0) := funext fun y => d.off y a
    rw [z];exact analyticAt_const

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

/-- The ordinary monic polynomial from the analytic factorization. -/
def weier (u : E → Space n) (x : E) : Polynomial ℝ :=
  X^n-∑ i : Fin n,C (u x i)*X^i.val

theorem weier_family {u : E → Space n} (h : AnalyticAt ℝ u o) :
    Family o (weier u) := by
  refine (const_family _).sub (family_sum (u:=fun i : Fin n => fun x => C (u x i)*X^i.val) ?_)
  intro i _
  have k : AnalyticAt ℝ (fun x => u x i) o :=
    (contDiff_apply ℝ ℝ i).contDiffAt.analyticAt.comp h
  exact (scalar_family k).mul (const_family _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem weier_eval (u : E → Space n) (x : E) (t : ℝ) :
    (weier u x).eval t=remainder (u x) t := by
  simp only [weier,remainder,read_apply,eval_sub,eval_pow,eval_X,eval_finsetSum,
    eval_mul,eval_C,mul_comm]

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem weier_ne (u : E → Space n) (x : E) : weier u x ≠0 := by
  have e : (weier u x).coeff n=1 := by
    rw [weier,coeff_sub,coeff_X_pow_self,finsetSum_coeff,Finset.sum_eq_zero,sub_zero]
    intro i _
    rw [coeff_C_mul_X_pow,if_neg]
    exact (ne_of_lt i.isLt).symm
  intro k
  rw [k,coeff_zero] at e
  exact zero_ne_one e

def Models (P : E → Polynomial ℝ) (f : E × ℝ → ℝ) :=
  Family 0 P ∧ (∀ x,P x≠0) ∧
    ∃ w : Prop,∀ᶠ z in 𝓝 0,f z=0 ↔ evalAt P z=0 ∨ w

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {f : E × ℝ → ℝ}

theorem model_unit (w : Prop) (v : ∀ᶠ z in 𝓝 0,f z=0 ↔ w) :
    Models (fun _ => 1) f :=
  ⟨const_family _,fun _ => one_ne_zero,w,v.mono fun _ e => by simpa [evalAt] using e⟩

theorem model_of_prepared (h : Prepared f n) :
    ∃ P : E → Polynomial ℝ,Models P f := by
  obtain ⟨u,g,a,_,b,v,e⟩ := h
  refine ⟨weier u,weier_family a,weier_ne u,False,?_⟩
  filter_upwards [e,b.continuousAt.eventually_ne v] with z i j
  rw [i,evalAt,weier_eval,mul_eq_zero,or_iff_left j,or_false]

theorem model [FiniteDimensional ℝ E] (c : AnalyticAt ℝ f 0)
    (d : (∀ᶠ t in 𝓝 (0:ℝ),f (0,t)=0) → ∀ᶠ z in 𝓝 0,f z=0) :
    ∃ P : E → Polynomial ℝ,Models P f := by
  by_cases u : f 0=0
  · by_cases v : ∀ᶠ t in 𝓝 (0:ℝ),f (0,t)=0
    · exact ⟨_,model_unit True ((d v).mono fun _ i => iff_of_true i trivial)⟩
    · obtain ⟨_,_,w⟩ := preparation c u v
      exact model_of_prepared w
  · exact ⟨_,model_unit False
      ((c.continuousAt.eventually_ne u).mono fun _ j => iff_of_false j id)⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {X : Type} {T : E × ℝ → X} {f : X → ℝ}

theorem Models.status (h : Models P (f ∘ T)) :
    ∃ V∈𝓝 (0 : E × ℝ),∀ A ⊆ V,UniformOn (Zeros (evalAt P)) A →
      UniformOn (Zeros f) (T '' A) := by
  obtain ⟨w,k⟩ := h.2.2
  refine ⟨_,k,?_⟩
  rintro A d r _ ⟨x,i,rfl⟩ _ ⟨y,j,rfl⟩
  exact (d i).trans ((or_congr (r x i y j) Iff.rfl).trans (d j).symm)

def Descent (F : Set (X → ℝ)) (T : E × ℝ → X) :=
  ∃ S : Finset (E → Polynomial ℝ),(∀ q∈S,Family 0 q ∧ ∀ y,q y≠0) ∧
    ∃ V∈𝓝 (0 : E × ℝ),∀ A ⊆ V,Labelled S A → Tests F (T '' A)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

theorem descend {X : Type} {T : E × ℝ → X} {F : Set (X → ℝ)}
    (i : F.Finite) (h : ∀ f∈F,∃ P,Models P (f ∘ T)) : Descent F T := by
  classical
  induction F,i using Set.Finite.induction_on with
  | empty => exact ⟨∅,by simp,univ,univ_mem,fun _ _ _ _ k => (notMem_empty _ k).elim⟩
  | @insert f F _ _ ih =>
    obtain ⟨S,b,U,u,k⟩ := ih (fun g e => h _ (mem_insert_of_mem f e))
    obtain ⟨P,w⟩ := h f (mem_insert _ _)
    obtain ⟨V,v,j⟩ := w.status
    refine ⟨insert P S,?_,U ∩ V,inter_mem u v,?_⟩
    · intro q e
      rcases Finset.mem_insert.mp e with rfl|a
      · exact ⟨w.1,w.2.1⟩
      · exact b _ a
    · intro A d a g l
      rcases l with rfl|r
      · exact j A (d.trans inter_subset_right) (a _ (Finset.mem_insert_self _ _))
      · exact k A (d.trans inter_subset_left)
          (fun q t => a _ (Finset.mem_insert_of_mem t)) _ r

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.family_sum
#print axioms ClosedSimilarity.Preparation.Family.nearby
#print axioms ClosedSimilarity.Preparation.weier_family
#print axioms ClosedSimilarity.Preparation.weier_eval
#print axioms ClosedSimilarity.Preparation.weier_ne
#print axioms ClosedSimilarity.Preparation.model_unit
#print axioms ClosedSimilarity.Preparation.model_of_prepared
#print axioms ClosedSimilarity.Preparation.model
#print axioms ClosedSimilarity.Preparation.Models.status
#print axioms ClosedSimilarity.Preparation.descend
