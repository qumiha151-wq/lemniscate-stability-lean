import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Migration.MaterialNativeClock

noncomputable section
open Polynomial
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed

/-- Evaluation at an integer radix detects equality when each possible error
coefficient has absolute value smaller than the radix. -/
theorem zero_of_packed_zero {B:ℤ} (hb:B≠0) (p:ℤ[X]) (root:p.eval B=0)
    (small:∀n,(p.coeff n).natAbs<B.natAbs) : p=0 := by
  have coeff_zero (q:ℤ[X]) (eq:q.eval B=0) (sm:∀n,(q.coeff n).natAbs<B.natAbs) :
      q.coeff 0=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (IsRoot.dvd_coeff_zero (show q.IsRoot B from eq)) (sm 0)
  ext n
  simp only [Polynomial.coeff_zero]
  induction n generalizing p with
  | zero => exact coeff_zero p root small
  | succ n ih =>
    have h0:=coeff_zero p root small
    have identity:=congrArg (eval B) (p.X_mul_divX_add)
    rw [eval_add,eval_mul,eval_X,eval_C,h0,add_zero,root] at identity
    simpa only [coeff_divX] using ih p.divX ((mul_eq_zero.mp identity).resolve_left hb)
      (fun j=>by simpa only [coeff_divX] using small (j+1))

/-- Coefficient and degree bounds propagate by integer arithmetic. -/
structure Bound (p:ℤ[X]) (deg cap:ℕ) : Prop where
  degree_le : p.natDegree≤deg
  coeff_le : ∀j,(p.coeff j).natAbs≤cap

theorem Bound.mul {p q:ℤ[X]} {d e c h:ℕ} (x:Bound p d c) (y:Bound q e h) :
    Bound (p*q) (d+e) ((d+e+1)*(c*h)) := by
  have deg: (p*q).natDegree≤d+e := natDegree_mul_le.trans (Nat.add_le_add x.degree_le y.degree_le)
  refine ⟨deg,?_⟩
  intro j
  by_cases hj:j≤d+e
  · rw [coeff_mul]
    apply (Int.natAbs_sum_le _ _).trans
    calc ∑ k ∈ Finset.antidiagonal j, (p.coeff k.1 * q.coeff k.2).natAbs
        ≤ ∑ _k ∈ Finset.antidiagonal j, c*h :=
            Finset.sum_le_sum (fun k _=>by rw [Int.natAbs_mul];exact Nat.mul_le_mul (x.coeff_le _) (y.coeff_le _))
        _ ≤ (d+e+1)*(c*h) := by
          simp only [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hj)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt deg (lt_of_not_ge hj))]
    exact Nat.zero_le _

theorem Bound.add {p q:ℤ[X]} {d e c h:ℕ} (x:Bound p d c) (y:Bound q e h) :
    Bound (p+q) (max d e) (c+h) := by
  refine ⟨natDegree_add_le _ _ |>.trans (max_le_max x.degree_le y.degree_le),?_⟩
  intro j
  rw [coeff_add]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (x.coeff_le j) (y.coeff_le j))

theorem Bound.neg {p:ℤ[X]} {d c:ℕ} (x:Bound p d c) : Bound (-p) d c := by
  exact ⟨by simpa only [natDegree_neg] using x.degree_le,fun j=>by simpa using x.coeff_le j⟩

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.zero_of_packed_zero
