module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! The tangential system, triangular normal block and elimination of gap times
in the logarithmic rank argument. The construction of the analytic flag and
the verified enclosures for the frequency jets are independent inputs. -/
public noncomputable section
open Finset
namespace FiveQuestions.Twist

variable {K : Type*} [Field K]

def row (l p : K × K) : K := l.1 * p.1 + l.2 * p.2
def wedge (l h : K × K) : K := l.1 * h.2 - l.2 * h.1

theorem independent {l h p q : K × K} (det : wedge l h ≠ 0)
    (hl : row l p = row l q) (hh : row h p = row h q) : p = q := by
  have h1 : wedge l h * (p.1 - q.1) =
      h.2 * (row l p - row l q) - l.2 * (row h p - row h q) := by
    unfold wedge row
    ring
  have h2 : wedge l h * (p.2 - q.2) =
      l.1 * (row h p - row h q) - h.1 * (row l p - row l q) := by
    unfold wedge row
    ring
  rw [hl, hh, sub_self, sub_self, mul_zero, mul_zero, sub_self] at h1 h2
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left det))
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left det))

/-- The input of an open path may be its prescribed zero end. A cycle
can be cut anywhere and the last row discarded at this step. -/
theorem propagate {m : ℕ} {p e : ℕ → K × K} {l : K × K}
    (det : ∀ j < m, wedge l (e j) ≠ 0)
    (osc : ∀ j ≤ m, row l (p j) = 0)
    (gap : ∀ j < m, row (e j) (p j) = row (e j) (p (j+1))) :
    ∀ j ≤ m, p j = p 0 := by
  intro j
  induction j with
  | zero => intro; rfl
  | succ j ih =>
    intro hj
    have h : j < m := hj
    have a := independent (det j h) ((osc j h.le).trans (osc (j+1) hj).symm) (gap j h)
    exact a.symm.trans (ih h.le)

theorem open_kernel {m : ℕ} {p e : ℕ → K × K} {l : K × K}
    (det : ∀ j < m, wedge l (e j) ≠ 0)
    (osc : ∀ j ≤ m, row l (p j) = 0)
    (gap : ∀ j < m, row (e j) (p j) = row (e j) (p (j+1)))
    (start : p 0 = 0) : ∀ j ≤ m, p j = 0 :=
  fun j hj => (propagate det osc gap j hj).trans start

/-- No lower bound for a single weight is needed. -/
theorem cycle_kernel {m : ℕ} {p e : ℕ → K × K} {l h : K × K} {w : ℕ → K}
    (det : ∀ j < m, wedge l (e j) ≠ 0)
    (spin : wedge l h ≠ 0)
    (osc : ∀ j ≤ m, row l (p j) = 0)
    (gap : ∀ j < m, row (e j) (p j) = row (e j) (p (j+1)))
    (norm : ∑ j ∈ range (m+1), w j = 1)
    (ang : ∑ j ∈ range (m+1), w j * row h (p j) = 0) :
    ∀ j ≤ m, p j = 0 := by
  have hp := propagate det osc gap
  have h0 : row h (p 0) = 0 := by
    calc row h (p 0)
        = (∑ j ∈ range (m+1), w j) * row h (p 0) := by rw [norm, one_mul]
      _ = ∑ j ∈ range (m+1), w j * row h (p j) := by
        rw [sum_mul]
        refine sum_congr rfl (fun j hj => ?_)
        rw [hp j (Nat.le_of_lt_succ (mem_range.mp hj))]
      _ = 0 := ang
  have hz (v : K × K) : row v (0 : K × K) = 0 := by simp [row]
  exact open_kernel det osc gap (independent spin
    ((osc 0 (Nat.zero_le m)).trans (hz l).symm) (h0.trans (hz h).symm))

theorem weights {m : ℕ} {p : ℕ → K × K} {l : K × K} {w v : ℕ → K}
    (z : ∀ j < m, p j = 0)
    (eqn : ∀ j < m, v j + w j * (row l (p j) -
      ∑ i ∈ range m, w i * row l (p i)) = 0) :
    ∀ j < m, v j = 0 := by
  have h : ∑ i ∈ range m, w i * row l (p i) = 0 :=
    sum_eq_zero (fun i hi => by simp [z i (mem_range.mp hi), row])
  intro j hj
  have a := eqn j hj
  rw [h, z j hj] at a
  simpa [row] using a

/-- One row of the logarithmic equation. U is dlog(X/A), t = 1/T. -/
theorem log_gap {t T Ω v dO U : K} (ht : t*T = 1) (hΩ : Ω ≠ 0)
    (e : U = -T*dO + T*Ω*v) : v - dO/Ω - t*U/Ω = 0 := by
  have h : t*U = -dO + Ω*v := by
    rw [e]
    calc t * (-T*dO + T*Ω*v)
        = t*T*(-dO + Ω*v) := by ring
      _ = _ := by rw [ht, one_mul]
  rw [h]
  field_simp
  ring

theorem angle_entry {w K0 dK v H J : K} (eqn : v - H - J = 0) :
    w * (dK - K0*v) = w * (dK - K0*H) - w*K0*J := by
  rw [show v = H + J from (sub_eq_iff_eq_add.mp (sub_eq_zero.mp eqn)).trans
    (add_comm _ _)]
  ring

/-- The diagonal orders need not be one. This is the normal block after
specializing all the holomorphic coefficients. -/
theorem flag_kernel {n : ℕ} {a : ℕ → ℕ → K} {v : ℕ → K}
    (diag : ∀ k < n, a k k ≠ 0)
    (triangle : ∀ k < n, ∀ j < k, a k j = 0)
    (eqn : ∀ k < n, ∑ j ∈ range n, a k j * v j = 0) :
    ∀ j < n, v j = 0 := by
  induction n with
  | zero => exact fun j hj => (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    have e := eqn n (Nat.lt_succ_self n)
    rw [sum_range_succ, sum_eq_zero (fun j hj =>
      show a n j * v j = 0 by rw [triangle n (Nat.lt_succ_self n) j
        (mem_range.mp hj), zero_mul]), zero_add] at e
    have last := (mul_eq_zero.mp e).resolve_left (diag n (Nat.lt_succ_self n))
    have rest := ih (fun j hj => diag j (Nat.lt_succ_of_lt hj))
      (fun j hj => triangle j (Nat.lt_succ_of_lt hj))
      (fun j hj => by
        have r := eqn j (Nat.lt_succ_of_lt hj)
        simpa [sum_range_succ, last] using r)
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h|h
    · exact h ▸ last
    · exact rest j h

theorem twist_model (s : ℝ) (hs : s^2 = 7) :
    wedge (-17*s/60, 7/20) (-31/20, 7*s/60) = 14/45 := by
  unfold wedge
  dsimp
  linarith only [hs]

#print axioms independent
#print axioms propagate
#print axioms open_kernel
#print axioms cycle_kernel
#print axioms weights
#print axioms log_gap
#print axioms angle_entry
#print axioms flag_kernel
#print axioms twist_model
end FiveQuestions.Twist
