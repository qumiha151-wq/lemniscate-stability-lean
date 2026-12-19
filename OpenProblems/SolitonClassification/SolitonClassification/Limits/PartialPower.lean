import SolitonClassification.Limits.IncompleteMoment

/-! # Elliptic substitution on a support period that need not close in the plane -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Trace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : Trace Y W)
include a




theorem substitute_partial {L : ℝ} (h : Ellipse Y W) (f : ℝ → ℝ) (c : Continuous f) :
    (∫ x in (0:ℝ)..L, f (angleFrom W 0 x)*angular W x) =
      ∫ x in (0:ℝ)..angleFrom W 0 L, f x := by
  have e : spanAt W 0=univ := a.whole a.peak_pos (a.central_area (norm_pos_iff.mp h.1))
  have j (x) : x∈spanAt W 0 := by rw [e];trivial
  have u := intervalIntegral.integral_comp_mul_deriv
    (a:=(0:ℝ)) (b:=L) (f:=angleFrom W 0) (f':=angular W)
    (fun x _ => a.angle_d a.peak_pos (j x))
    ((a.angular_c 0).mono (fun x _ => j x)) c
  rw [angle_self] at u
  exact u

theorem partial_power {L : ℝ} (h : Ellipse Y W)
    (e : ratio Y=1 ∨ ∃ q : ℕ, 1≤q ∧ angleFrom W 0 L=q*π) (j : ℕ) :
    (∫ x in (0:ℝ)..L, radius W x^j) =
      angleFrom W 0 L/(2*π)/omega0*ovalMoment (ratio Y) (j+1) := by
  let f x := ovalWeight (ratio Y) x^(j+1)
  have c : Continuous f := (weight_cont _).pow _
  have i := a.substitute_partial (L:=L) h f c
  have k (x : ℝ) : f (angleFrom W 0 x)*angular W x=omega0*radius W x^j := by
    unfold f
    rw [←h.weight x,angular,pow_succ]
    field_simp [(radius_pos (h.2.2.2.2.2.2 x).1).ne']
  simp_rw [k,intervalIntegral.integral_const_mul] at i
  unfold f at i
  rw [partial_oval e] at i
  rw [div_mul_eq_mul_div,eq_div_iff omega0_pos.ne',mul_comm]
  exact i


end Trace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.partial_power
