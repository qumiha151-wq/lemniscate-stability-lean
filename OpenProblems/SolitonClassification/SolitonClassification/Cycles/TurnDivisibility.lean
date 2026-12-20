import SolitonClassification.Cycles.PrimitiveIndex

/-! # Quantize the least support angle by bounding its multiplicity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {p : Profile} {L : ℝ} {d : ℕ} (h : IndexOf p L d)
include h

theorem lap_rotation {N M : ℕ} (c : Mirror.Counted N M p) :
    d*|p.totalTurn (L/p.A)|=N*(2*π) := by
  rw [←c.winding,repeated_angle h,abs_mul,angle_physical]
  simp [abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ)≤d)]

theorem lap_bounded {N M : ℕ} (c : Mirror.Counted N M p) :
    |p.totalTurn (L/p.A)|≤N*(2*π) := by
  rw [←lap_rotation h c]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast h.pos)

omit h in
theorem integer_step {m n : ℕ} (v : |(m:ℝ)-n|<1) : m=n := by
  obtain ⟨i,j⟩ := abs_lt.mp v
  rcases lt_trichotomy m n with a|a|a
  · have u : (m:ℝ)+1≤n := by exact_mod_cast (show m+1≤n from a)
    linarith
  · exact a
  have u : (n:ℝ)+1≤m := by exact_mod_cast (show n+1≤m from a)
  linarith

theorem angle_count {N M : ℕ} (c : Mirror.Counted N M p)
    (b : Estimate p (L/p.A) (π/(4*N+1))) :
    2*N=d*turns p (L/p.A) := by
  let u := L/p.A
  have w : (1:ℝ)≤turns p u := by exact_mod_cast b.positive
  have a : (d:ℝ)*|p.totalTurn u|=N*(2*π) := lap_rotation h c
  have i := (abs_lt.mp b.nearest).1
  change -(π/2) < |p.totalTurn u|-turns p u*π at i
  have e : π/2 < |p.totalTurn u| := by nlinarith [pi_pos]
  have z : (0:ℝ)<d := by exact_mod_cast h.pos
  have j : (d:ℝ)<4*N+1 := by
    apply lt_of_mul_lt_mul_right _ pi_pos.le
    nlinarith [mul_lt_mul_of_pos_left e z,pi_pos]
  apply integer_step
  have y : (d:ℝ)*|miss p u|<π := by
    have q := (lt_div_iff₀ (by positivity : (0:ℝ)<4*N+1)).mp b.winding
    exact (mul_le_mul_of_nonneg_right j.le (abs_nonneg _)).trans_lt (by rw [mul_comm];exact q)
  rw [←abs_of_pos z,←abs_mul,miss,mul_sub,a,
    show (N:ℝ)*(2*π)-d*(turns p u*π)=(((2*N:ℕ):ℝ)-↑(d*turns p u)) * π by push_cast;ring,
    abs_mul,abs_of_pos pi_pos] at y
  exact lt_of_mul_lt_mul_right (by rwa [one_mul]) pi_pos.le

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.angle_count
