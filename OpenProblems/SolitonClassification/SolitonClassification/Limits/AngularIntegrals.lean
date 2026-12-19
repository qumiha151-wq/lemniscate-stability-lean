import SolitonClassification.Limits.EllipseTurns

/-! # Substitution by the global oscillator angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem count_cycles {f : ℝ → ℝ} {p : ℝ} (c : Continuous f)
    (h : Function.Periodic f p) (q : ℕ) :
    (∫ t in (0:ℝ)..(q:ℝ)*p, f t) = q*(∫ t in (0:ℝ)..p, f t) := by
  induction q with
  | zero => simp
  | succ q i =>
    rw [Nat.cast_succ,add_mul,one_mul,←intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable (μ:=volume) 0 (q*p)) (c.intervalIntegrable _ _),
      h.intervalIntegral_add_eq _ 0,zero_add,i,add_mul,one_mul]

namespace ClosedTrace
variable {Y W : ℝ → ℂ} {L s t : ℝ} (a : ClosedTrace Y W L)
include a


theorem substitute_angle (h : Ellipse Y W) (f : ℝ → ℝ) (c : Continuous f) :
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

theorem power_integral (h : Ellipse Y W) {q : ℕ} (e : angleFrom W 0 L=q*(2*π)) (j : ℕ) :
    (∫ x in (0:ℝ)..L, radius W x^j) =
      (q:ℝ)/omega0*(∫ x in (0:ℝ)..(2*π), ovalWeight (ratio Y) x^(j+1)) := by
  let f x := ovalWeight (ratio Y) x^(j+1)
  have c : Continuous f := (weight_cont _).pow _
  have d : Function.Periodic f (2*π) := (weight_period _).comp fun y => y^(j+1)
  have i := a.substitute_angle h f c
  rw [e,count_cycles c d] at i
  have k (x : ℝ) : f (angleFrom W 0 x)*angular W x=omega0*radius W x^j := by
    unfold f
    rw [←h.weight x,angular,pow_succ]
    field_simp [(radius_pos (h.2.2.2.2.2.2 x).1).ne']
  simp_rw [k,intervalIntegral.integral_const_mul] at i
  rw [div_mul_eq_mul_div,eq_div_iff omega0_pos.ne',mul_comm]
  exact i

end ClosedTrace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.count_cycles
#print axioms ClosedSimilarity.Limits.ClosedTrace.substitute_angle
#print axioms ClosedSimilarity.Limits.ClosedTrace.power_integral
