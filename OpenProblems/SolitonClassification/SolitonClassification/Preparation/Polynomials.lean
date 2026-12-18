import SolitonClassification.Preparation.Weierstrass

/-! # Polynomial families and analytic coefficients -/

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

def Bound (P : E → Polynomial ℝ) (n : ℕ) := ∀ x,(P x).natDegree ≤ n

/-- Polynomial in the last variable, with locally analytic coefficients
at the base point and a common finite degree bound. -/
structure Family (o : E) (P : E → Polynomial ℝ) : Prop where
  analytic : ∀ i,AnalyticAt ℝ (fun x => (P x).coeff i) o
  bounded : ∃ m,Bound P m

def evalAt (P : E → Polynomial ℝ) (z : E × ℝ) := (P z.1).eval z.2

theorem scalar_family {f : E → ℝ} (h : AnalyticAt ℝ f o) :
    Family o (fun x => C (f x)) := by
  refine ⟨fun i => ?_,0,fun _ => by simp⟩
  by_cases e : i=0
  · simpa [e] using h
  · simp only [coeff_C,if_neg e];exact analyticAt_const

theorem const_family (D : Polynomial ℝ) : Family o (fun _ : E => D) :=
  ⟨fun _ => analyticAt_const,_,fun _ => le_refl _⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

theorem analytic_sum {I : Type} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : I → E → Y} (s : Finset I) (a : ∀ i∈s,AnalyticAt ℝ (H i) x) :
    AnalyticAt ℝ (fun w => ∑ i ∈ s,H i w) x := by
  simpa only [←Finset.sum_apply] using s.analyticAt_sum a

theorem Family.mul (p : Family o P) (q : Family o Q) : Family o (fun x => P x * Q x) := by
  obtain ⟨m,d⟩ := p.bounded
  obtain ⟨n,w⟩ := q.bounded
  refine ⟨fun i => ?_,m+n,fun y => natDegree_mul_le.trans (Nat.add_le_add (d y) (w y))⟩
  simp only [coeff_mul]
  exact analytic_sum (H:=fun j : ℕ × ℕ => fun y => (P y).coeff j.1 * (Q y).coeff j.2)
    _ (fun j _ => (p.analytic j.1).mul (q.analytic j.2))

theorem Family.add (p : Family o P) (q : Family o Q) : Family o (fun x => P x + Q x) := by
  obtain ⟨m,d⟩ := p.bounded
  obtain ⟨n,w⟩ := q.bounded
  refine ⟨fun i => ?_,max m n,fun y =>
    (natDegree_add_le _ _).trans (max_le_max (d y) (w y))⟩
  simp only [coeff_add];exact (p.analytic i).add (q.analytic i)

theorem Family.sub (p : Family o P) (q : Family o Q) : Family o (fun x => P x - Q x) := by
  obtain ⟨m,d⟩ := p.bounded
  obtain ⟨n,w⟩ := q.bounded
  refine ⟨fun i => ?_,max m n,fun y =>
    (natDegree_sub_le _ _).trans (max_le_max (d y) (w y))⟩
  simp only [coeff_sub];exact (p.analytic i).sub (q.analytic i)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

theorem Family.diff (p : Family o P) : Family o (fun x => derivative (P x)) := by
  obtain ⟨m,d⟩ := p.bounded
  refine ⟨fun i => ?_,m-1,fun y =>
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (d y) _)⟩
  simp only [coeff_derivative]
  exact (p.analytic _).mul analyticAt_const

def simultaneous (P Q : E → Polynomial ℝ) (x : E) := P x * P x + Q x * Q x

theorem Family.both (p : Family o P) (q : Family o Q) : Family o (simultaneous P Q) :=
  (p.mul p).add (q.mul q)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem simultaneous_iff :
    (simultaneous P Q x).eval t=0 ↔ (P x).eval t=0 ∧ (Q x).eval t=0 := by
  simp only [simultaneous,eval_add,eval_mul]
  exact ⟨fun h => ⟨by nlinarith [sq_nonneg ((Q x).eval t)],
    by nlinarith [sq_nonneg ((P x).eval t)]⟩,by rintro ⟨a,b⟩;simp [a,b]⟩

def drop (P : E → Polynomial ℝ) (n : ℕ) (x : E) := P x-C ((P x).coeff n)*X^n

theorem Family.drop (p : Family o P) (n : ℕ) : Family o (drop P n) :=
  p.sub ((scalar_family (p.analytic n)).mul (const_family _))

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

theorem Bound.off (p : Bound P n) (x : E) {i : ℕ} (j : n < i) :
    (P x).coeff i=0 := natDegree_le_iff_coeff_eq_zero.mp (p x) i j

theorem Bound.clip (p : Bound P (n+1)) : Bound (drop P (n+1)) n := by
  intro y
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i e
  rw [drop,coeff_sub,coeff_C_mul_X_pow]
  split
  · subst i;exact sub_self _
  · rename_i w
    rw [p.off y (show n+1 < i from by omega),sub_zero]

theorem drop_eq (k : (P x).coeff n=0) : drop P n x=P x := by simp [drop,k]

theorem Bound.diff (p : Bound P (n+1)) : Bound (fun x => derivative (P x)) n := by
  intro y
  apply (natDegree_derivative_le _).trans
  exact Nat.sub_le_sub_right (p y) 1

theorem diff_ne (e : (P x).coeff (n+1)≠0) : derivative (P x) ≠ 0 := by
  intro a
  have z := congrArg (fun B : Polynomial ℝ => B.coeff n) a
  simp only [coeff_derivative,coeff_zero] at z
  exact mul_ne_zero e (by positivity) z

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.scalar_family
#print axioms ClosedSimilarity.Preparation.const_family
#print axioms ClosedSimilarity.Preparation.Family.mul
#print axioms ClosedSimilarity.Preparation.Family.add
#print axioms ClosedSimilarity.Preparation.Family.sub
#print axioms ClosedSimilarity.Preparation.Family.diff
#print axioms ClosedSimilarity.Preparation.simultaneous_iff
#print axioms ClosedSimilarity.Preparation.Family.drop
#print axioms ClosedSimilarity.Preparation.Bound.clip
#print axioms ClosedSimilarity.Preparation.Bound.diff
#print axioms ClosedSimilarity.Preparation.diff_ne
