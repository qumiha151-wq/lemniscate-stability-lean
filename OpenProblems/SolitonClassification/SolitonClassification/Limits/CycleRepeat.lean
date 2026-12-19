import SolitonClassification.Limits.ArcStep

/-! # The exact rational turn test after any number of cycles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem spin_integral {t : ℝ} : spin t=1 ↔ ∃ n : ℤ, t=n*(2*π) := by
  rw [spin,Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  rw [←mul_assoc,mul_left_inj' Complex.I_ne_zero]
  norm_cast

theorem repeat_spin {f : ℝ → ℂ} {l α : ℝ} (h : ∀ t, f (t+l)=spin α*f t)
    (n : ℕ) (x : ℝ) : f (x+n*l)=spin (n*α)*f x := by
  induction n with
  | zero => simp [spin_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,h,ih,add_mul,one_mul,spin_add]
    ring

theorem repeat_angle {f : ℝ → ℝ} {l α : ℝ} (h : ∀ t, f (t+l)=f t+α)
    (n : ℕ) (x : ℝ) : f (x+n*l)=f x+n*α := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,h,ih]
    ring

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.spin_integral
#print axioms ClosedSimilarity.Limits.Branch.repeat_spin
#print axioms ClosedSimilarity.Limits.Branch.repeat_angle
