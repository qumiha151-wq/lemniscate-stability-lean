import SolitonClassification.Limits.OrbitIntegral

/-! # Integrate a total derivative, including the logarithmic test -/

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

theorem vanishing (o : Bool) (n : ℕ) (F : Test) {v : ℝ → ℝ}
    (a : Function.Periodic v p.length)
    (h : ∀ t, D p o t v (weight p n t*read g o t F)) :
    Q g o n F=0 := by
  have k (t : ℝ) : HasDerivAt (fun u => sign o*v u) (factor p n t*read g o t F) t := by
    apply ((h t).deriv.const_mul _).congr_deriv
    rw [speed,weight,factor,←root_sq,←mul_assoc,←mul_div_assoc,sign_mul]
    have := s_pos g t
    field_simp
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => k t)
    ((sample_c g o n F).intervalIntegrable 0 p.length)
  rw [Q_eq,z,show v p.length=v 0 by simpa only [zero_add] using a 0,sub_self,zero_div]

theorem logarithm (o : Bool) : Q g o 1 (frame g).W=0 := by
  apply vanishing g o 1 _ (v:=fun t => -Real.log (p.slow.w t))
    (fun t => by dsimp only;rw [p.w_period p.lap t])
  intro t
  apply (((stress_d g o t).deriv.log (g.live t).ne').neg).congr_deriv
  rw [weight_succ g 0,density,pow_zero,one_mul]
  have := g.live t
  field_simp

def level (p : Circuit) := basic (fun _ => p.slow.w) (fun _ => p.slow.w_c)

theorem read_level (o : Bool) (t : ℝ) : read g o t (level p)=p.slow.w t := mul_one _

theorem lower (o : Bool) (n : ℕ) (F : Test) :
    Q g o (n+1) (level p*F)=Q g o n F := by
  rw [Q_eq,Q_eq]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [map_mul,read_level,factor,factor,
    show s p t*density p (n+1) t * (p.slow.w t*read g o t F)=
      s p t*(weight p (n+1) t)*read g o t F by rw [weight];ring,weight_succ g]

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.vanishing
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.logarithm
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.lower
