import SolitonClassification.Limits.ScaledDerivative

/-! # Stress, its square root and phase have the required scaled derivatives -/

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

theorem of_deriv (g : p.slow.Chart) {t h : ℝ} {f : ℝ → ℝ} (o : Bool)
    (a : HasDerivAt f h t) : D p o t f (sign o*s p t*h) := by
  have := s_pos g t
  apply a.congr_deriv
  rw [speed];field_simp
  linear_combination -h*sign_mul o

theorem stress_d (o : Bool) (t : ℝ) :
    D p o t p.slow.w (-p.slow.w t*read g o t (frame g).W) := by
  apply (of_deriv g o (p.slow.w_d (g.live t))).change
  rw [Frame.W,map_mul,read_Z,read_V,←root_sq]
  have := s_pos g t
  field_simp

theorem angle_d (o : Bool) (t : ℝ) :
    D p o t (θ g o) (p.slow.rate*p.slow.w t+read g o t (frame g).phase) := by
  apply (of_deriv g o (((g.derivative t).const_mul _).const_mul _)).change
  rw [p.slow.speed_eq,Frame.phase,map_smul,smul_eq_mul,map_mul,read_Z,read_M,
    ←show s p t=√(p.slow.w t) from rfl,←root_sq]
  have := s_pos g t
  have := p.slow.rate_pos
  field_simp
  ring_nf
  first | done | grind [sign_mul]

theorem root_d (o : Bool) (t : ℝ) :
    D p o t (s p) (-(s p t)*read g o t (frame g).W/2) := by
  apply ((stress_d g o t).deriv.sqrt (g.live t).ne').congr_deriv
  rw [←show s p t=√(p.slow.w t) from rfl,←root_sq]
  have := s_pos g t
  field_simp

theorem divide_d {t h : ℝ} {f : ℝ → ℝ} (o : Bool) (a : HasDerivAt f h t) :
    D p o t (fun u => f u/s p u)
      (sign o*h+(1/2:ℝ)*(f t/s p t*read g o t (frame g).W)) := by
  have i := s_pos g t
  apply ((of_deriv g o a).deriv.div (root_d g o t).deriv i.ne').congr_deriv
  field_simp
  ring

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.stress_d
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.angle_d
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.divide_d
