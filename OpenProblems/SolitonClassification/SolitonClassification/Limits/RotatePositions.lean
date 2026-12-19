import SolitonClassification.Limits.RotateFrames

/-! # The rotation of the frames also rotates the centered position -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

namespace Agreement
variable {p q : Profile} {g : p.slow.Chart} {k : q.slow.Chart} (a : Agreement g k)
include a

theorem generator : p.D=q.D := by
  have i := congrFun a.eqn 0
  have x : p.a=q.a := congrArg A i
  have y : p.b=q.b := congrArg B i
  rw [Profile.D,Profile.D,x,y]

theorem position {ρ : ℂ} {t : ℝ} (h : p.slow.T (g.time t)=ρ*q.slow.T (k.time t)) :
    p.slow.Y (g.time t)=ρ*q.slow.Y (k.time t) := by
  have j : p.slow.e (g.time t)=ρ*q.slow.e (k.time t) := by
    rw [p.slow.frame (g.live _),q.slow.frame (k.live _),h,(a.wave t).1,(a.wave t).2.1]
    ring
  have m := congrFun a.eqn t
  have x : p.along (g.time t)=q.along (k.time t) := congrArg X m
  have y : p.across (g.time t)=q.across (k.time t) := congrArg Y m
  have w := p.load_eq_frame (g.live (g.time t))
  rw [x,y,q.load_eq_frame (k.live _),a.generator] at w
  have u (z : Motion) (s : ℝ) (l : 0<z.w s) : conj (z.e s)*z.e s=1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,z.e_unit l,one_pow,Complex.ofReal_one]
  have l : q.D≠0 := by
    intro b
    have e := congrArg Complex.re b
    simp [Profile.D] at e
    exact q.ap.ne' e
  apply mul_left_cancel₀ l
  calc
    _ = q.D*p.slow.Y (g.time t)*conj (p.slow.e (g.time t))*p.slow.e (g.time t) :=
      by rw [mul_assoc,u _ _ (g.live _),mul_one]
    _ = _ := by rw [←w,j,←mul_assoc, mul_right_comm _ ρ,mul_assoc _ (conj _) _,u _ _ (k.live _)]
                ring

end Agreement

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Agreement.position
