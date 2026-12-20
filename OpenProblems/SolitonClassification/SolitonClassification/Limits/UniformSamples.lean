import SolitonClassification.Limits.OrbitEnvelope

/-! # Bound the normalized integral by one geometric sequence for all test degrees -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Orbit
variable {p : Circuit} (g : p.slow.Chart)

theorem pointwise {L : ℝ} (h : Envelope p L) (o : Bool) {n i j k : ℕ} (m : i+j+k≤6*n+6)
    (f : Wave) (t : ℝ) :
    |density p n t * read g o t ((frame g).atom i j k f)| ≤ (L^7)^(n+1)*‖f‖ := by
  have u := h.large
  have w := g.live t
  have z : L^n*(L^i*L^j*L^k) ≤ (L^7)^(n+1) := by
    rw [←pow_add,←pow_add,←pow_add,←pow_mul]
    exact pow_le_pow_right₀ u (by omega)
  rw [read_atom,←mul_assoc]
  simp only [density,abs_mul,abs_pow,abs_inv,abs_of_pos w]
  apply mul_le_mul _ (show |atPhase f (θ g o t)|≤‖f‖ from at_bound _ _)
    (abs_nonneg _) (by positivity)
  apply le_trans _ z
  gcongr
  · exact h.w _
  · exact h.x _ _
  · exact h.e _ _
  · exact h.y _

theorem Q_bound {L : ℝ} (h : Envelope p L) (o : Bool) (n : ℕ) :
    (frame g).Dom (Q g o n) (6*n+6) ((L^7)^(n+1)) := by
  intro i j k _ m f
  let F := (frame g).atom i j k f
  let A := (L^7)^(n+1)*‖f‖
  have t := volumeW_pos g
  rw [Q_eq,abs_div,abs_of_pos t,div_le_iff₀ t]
  apply (intervalIntegral.abs_integral_le_integral_abs p.length_pos.le).trans
  have e : A*volumeW p=∫ t in (0:ℝ)..p.length, A*s p t :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [e]
  apply intervalIntegral.integral_mono_on p.length_pos.le
    ((sample_c g o n F).abs.intervalIntegrable _ _)
    ((continuous_const.mul p.slow.w_c.sqrt).intervalIntegrable _ _)
  intro u _
  change |s p u*density p n u*read g o u F| ≤ A*s p u
  rw [mul_assoc,abs_mul,abs_of_pos (s_pos g u),mul_comm A]
  exact mul_le_mul_of_nonneg_left (pointwise g h o m f u) (s_pos g u).le

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.pointwise
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.Q_bound
