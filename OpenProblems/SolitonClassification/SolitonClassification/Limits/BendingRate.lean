import SolitonClassification.Limits.LocalBendingError

/-! # Uniform bending rate on every interval, including all low-stress contacts -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace StressWindow
variable {z : Motion} {C α : ℝ} (a : StressWindow z C α)
include a

theorem bending_error {B : ℝ} (j : 1≤B) (k : ∀ s, |excess s|≤B)
    (s t : ℝ) (l : s≤t) :
    |(∫ x in s..t, z.density x)-γ*(∫ x in s..t, z.w x)|≤
      8*C*B*(α^3+α^2*(t-s)) := by
  have c := a.Cpos
  have e := a.pos
  have b : 0<B := zero_lt_one.trans_le j
  have y : 0≤t-s := sub_nonneg.mpr l
  have r := (increment_estimate (fun x => z.primitive x-γ*cumulative z.w x)).join
    (A:=(B+1)*C*α^2) (B:=2*C*B*α^4) (R:=6*C*B*α^2) (δ:=α^2)
    (J:=fun x => B*α^3*z.r x) (η:=C*α^2)
    z.w_c (by positivity) (by positivity) (by positivity)
    (fun x => mul_nonneg (by positivity) (z.r_nn x)) (by apply le_of_eq;ring)
    a.enter (fun x m =>
      (mul_le_mul_of_nonneg_left (a.low m) (by positivity : 0≤B*α^3)).trans_eq (by ring))
    (a.high_bending j k) (fun u v i _ h => a.low_bending j u v i h) s t l
  simp only [increment] at r
  rw [show z.primitive t-γ*cumulative z.w t-(z.primitive s-γ*cumulative z.w s) =
      z.primitive t-z.primitive s-γ*(cumulative z.w t-cumulative z.w s) by ring,
      cumulative_sub z.w_c,←intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => z.primitive_d x) (z.density_c.intervalIntegrable _ _)] at r
  refine r.trans ?_
  have u (x : ℝ) : B*α^3*z.r x≤2*C*B*α^3 := by
    calc
      _ ≤ B*α^3*2 := by gcongr;exact a.global _
      _ ≤ C*(B*α^3*2) := le_mul_of_one_le_left (by positivity) a.large
      _ = _ := by ring
  have v : (B+1)*C*α^2*(t-s)≤(B+B)*C*α^2*(t-s) := by gcongr
  have w : 2*C*B*α^4≤2*C*B*α^3 := by
    rw [pow_succ α 3]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) a.small)
      (by positivity)
  linarith [u s,u t]

end StressWindow

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.StressWindow.bending_error
