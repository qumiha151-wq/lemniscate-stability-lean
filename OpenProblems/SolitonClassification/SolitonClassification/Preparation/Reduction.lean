import SolitonClassification.Preparation.Polynomials

/-! # Pseudo-division without fractions -/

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

/-- Cancel the proposed highest coefficient without dividing by
the leading coefficient, even where that coefficient vanishes. -/
def cancelTop (P Q : E → Polynomial ℝ) (m n : ℕ) (x : E) :=
  C ((P x).coeff m) * Q x - C ((Q x).coeff n) * (P x * X^(n-m))

theorem Family.cancel (p : Family o P) (q : Family o Q) (m n : ℕ) :
    Family o (cancelTop P Q m n) :=
  ((scalar_family (p.analytic _)).mul q).sub
    ((scalar_family (q.analytic _)).mul (p.mul (const_family _)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cancel_zero (d : (P x).coeff m≠0) (v : (P x).eval t=0) :
    (cancelTop P Q m n x).eval t=0 ↔ (Q x).eval t=0 := by
  simp [cancelTop,eval_mul,v,d]

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

theorem cancel_lower (p : Bound P m) (q : Bound Q (n+1)) (h : m ≤ n+1) :
    Bound (cancelTop P Q m (n+1)) n := by
  intro x
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i e
  rw [cancelTop, coeff_sub, coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',if_pos (by omega)]
  by_cases a : i=n+1
  · subst i
    rw [show n+1-(n+1-m)=m by omega,mul_comm,sub_self]
  · rw [q.off x (show n+1 < i by omega),p.off x (show m < i-(n+1-m) by omega)]
    simp

theorem never (p : Bound P 0) (h : P x≠0) (t : ℝ) : (P x).eval t≠0 := by
  have i : (P x).natDegree=0 := Nat.eq_zero_of_le_zero (p x)
  have j := leadingCoeff_ne_zero.mpr h
  rw [←coeff_natDegree,i] at j
  simpa [eval_eq_sum_range,i] using j

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

/-- One fixed polynomial family of lower degree suffices on the entire
stratum where the chosen leading coefficient is nonzero. -/
theorem reduce_degree (p : Family o P) (q : Family o Q) (b : Bound P (m+1)) :
    ∃ R : E → Polynomial ℝ,Family o R ∧ Bound R m ∧
      ∀ x t,(P x).coeff (m+1)≠0 → (P x).eval t=0 →
        ((R x).eval t=0 ↔ (Q x).eval t=0) := by
  obtain ⟨n,d⟩ := q.bounded
  induction n generalizing Q with
  | zero => exact ⟨Q,q,fun x => (d x).trans (Nat.zero_le m),fun _ _ _ _ => Iff.rfl⟩
  | succ n ih =>
    by_cases k : m+1≤n+1
    · obtain ⟨R,g,h,e⟩ := ih (p.cancel q (m+1) (n+1)) (cancel_lower b d k)
      exact ⟨R,g,h,fun x t l z => (e x t l z).trans (cancel_zero l z)⟩
    · exact ⟨Q,q,fun x => (d x).trans (show n+1≤m from by omega),fun _ _ _ _ => Iff.rfl⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.Family.cancel
#print axioms ClosedSimilarity.Preparation.cancel_zero
#print axioms ClosedSimilarity.Preparation.cancel_lower
#print axioms ClosedSimilarity.Preparation.never
#print axioms ClosedSimilarity.Preparation.reduce_degree
