import SolitonClassification.Limits.LoopInequality
import SolitonClassification.Limits.BendingRate

/-! # A uniform separation scale at positive normalized stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem forbid_loop {D C B h r x : ℝ} (d : 0<D) (p : 0<h) (q : 0<x) (s : 0<r)
    (k : B*r<D)
    (i : C*x≤r^2/2) (b : r≤h*(C*x+r^2/2)*x) (j : D*x≤B/h) : False := by
  have w : r≤h*r^2*x := b.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) p.le) q.le)
  have v : 1≤h*r*x := le_of_mul_le_mul_left (by linarith : r*1≤r*(h*r*x)) s
  have m := (le_div_iff₀ p).mp j
  exact (show B*r≤B*r from le_rfl).not_gt
    (calc
      B*r < D := k
      _ ≤ D*(h*r*x) := le_mul_of_one_le_right d.le v
      _ = D*x*h*r := by ring
      _ ≤ B*r := mul_le_mul_of_nonneg_right m s.le)

namespace StressWindow
variable {z : Motion} {C α : ℝ} (a : StressWindow z C α)
include a

theorem loop_bound {δ B s t : ℝ} (u : Sized C z) (b : 1≤B) (e : ∀ x, |excess x|≤B)
    (l : s<t) (y : z.Y t=z.Y s) (m : ∀ x∈Icc s t, δ≤z.w x)
    (f : 8*C*B*α^2≤γ*δ/4) (g : C*(t-s)≤γ*δ/4) :
    γ*δ/2*(t-s)≤8*C*B/z.h := by
  have h := (abs_le.mp (a.bending_error b e s t l.le)).1
  have i := intervalIntegral.integral_mono_on (μ:=volume) l.le
    (intervalIntegrable_const (c:=δ)) (z.w_c.intervalIntegrable _ _) m
  rw [intervalIntegral.integral_const,smul_eq_mul] at i
  rw [show α^3=1/z.h by rw [eq_div_iff z.hp.ne',mul_comm,a.eq]] at h
  rw [←mul_one_div (8*C*B)]
  linarith [z.return_flux u a.large l y,mul_le_mul_of_nonneg_left i γ_pos.le,
    mul_le_mul_of_nonneg_right f (sub_nonneg.mpr l.le),
    mul_le_mul_of_nonneg_right g (sub_nonneg.mpr l.le)]

end StressWindow

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.forbid_loop
#print axioms ClosedSimilarity.Limits.StressWindow.loop_bound
