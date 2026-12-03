import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace ClosedSimilarity.BernoulliReturn

/-- At a point attaining the largest stable or unstable coordinate of a finite cycle,
the past stable estimate or the future unstable estimate bounds that same maximum. -/
theorem cycle_normal_bound {M r C b : ℝ} (rho : r<1) (small : 2*C*M≤1-r)
    (Mnon : 0≤M) (rec : M≤r*M+C*(|b|+M^2)) :
    M≤(2*C/(1-r))*|b| := by
  have absorp:=mul_le_mul_of_nonneg_right small Mnon
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  nlinarith

/-- Periodic displacement with a uniformly oriented linear pitch term and a smaller
quadratic remainder forces the pitch to vanish. Cycle length is arbitrary. -/
theorem periodic_drift_zero {b eta K : ℝ} {a beta : ℕ→ℝ} {q : ℕ}
    (qpos : 0<q) (period : a q=a 0) (gap : K*|b|<eta) (drift : ∀j,eta≤beta j)
    (err : ∀j,|a (j+1)-a j-b*beta j|≤K*b^2) : b=0 := by
  rcases lt_trichotomy b 0 with neg|zero|pos
  · have bg := mul_lt_mul_of_pos_right gap (neg_pos.mpr neg)
    rw [abs_of_neg neg] at bg
    have dec : StrictMono (fun j=> -a j) := strictMono_nat_of_lt_succ fun j=>by
      have bound:= (abs_le.mp (err j)).2
      have sign:=mul_le_mul_of_nonpos_left (drift j) neg.le
      nlinarith
    have h:=dec qpos
    simp only [period] at h
    exact False.elim (lt_irrefl _ h)
  · exact zero
  · have bg:=mul_lt_mul_of_pos_right gap pos
    rw [abs_of_pos pos] at bg
    have inc : StrictMono a := strictMono_nat_of_lt_succ fun j=>by
      have bound:=(abs_le.mp (err j)).1
      have sign:=mul_le_mul_of_nonneg_left (drift j) pos.le
      nlinarith
    have h:=inc qpos
    rw [period] at h
    exact False.elim (lt_irrefl _ h)

/-- Algebraic conclusion of the pitch estimate in a tube where the radial derivative
and radial coordinate never vanish together. -/
theorem pitch_bound_of_averages {m C D b B : ℝ} (mpos : 0<m) (Cpos : 0≤C) (Dpos : 0≤D)
    (rad : m≤D+C*Real.sqrt D) (bal : |b| * D≤B) :
    min (m/2) ((m/(2*(C+1)))^2)≤D ∧
      |b|≤B/(min (m/2) ((m/(2*(C+1)))^2)) := by
  have c : 0<2*(C+1) := by linarith
  have e : 0<m/(2*(C+1)) := div_pos mpos c
  have lower : min (m/2) ((m/(2*(C+1)))^2)≤D := by
    by_cases h : m/2≤D
    · exact (min_le_left _ _).trans h
    · have g : m/(2*(C+1))≤Real.sqrt D := by
        apply (div_le_iff₀ c).mpr
        nlinarith [Real.sqrt_nonneg D]
      exact (min_le_right _ _).trans (by nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg D] : -(Real.sqrt D)≤m/(2*(C+1))) g,Real.sq_sqrt Dpos])
  refine ⟨lower,(le_div_iff₀ (lt_min (by linarith) (sq_pos_of_pos e))).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_left lower (abs_nonneg b)).trans bal

#print axioms cycle_normal_bound
#print axioms periodic_drift_zero
#print axioms pitch_bound_of_averages
end ClosedSimilarity.BernoulliReturn
