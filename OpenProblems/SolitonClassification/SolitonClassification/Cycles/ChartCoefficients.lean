import SolitonClassification.Cycles.WaveReturn

/-! # Reading the generator perturbations and exact clock from an arbitrary phase chart -/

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

variable {p : Profile} (g : p.slow.Chart)

def gain (x : ℝ) := p.lapse (g.time x)*(p.slow.speed (g.time x))⁻¹

theorem projected (x : ℝ) :
    (Profile.viewArc g).Follows p.H⁻¹ (g.time x) (p.lapse (g.time x))
      ((p.a-1)*atPhase u (p.slow.rate*x)+p.b*atPhase vW (p.slow.rate*x))
      (-(p.a-1)*atPhase vW (p.slow.rate*x)+p.b*atPhase u (p.slow.rate*x)) := by
  have k := Physical.follows (p.transfer g) (g.time x)
  have i := Physical.at_u (p.transfer g) (g.time x)
  have j := Physical.at_velocity (p.transfer g) (g.time x)
  have a : Exponential.Orbit.θ (p.transfer g) true (g.time x)=p.slow.rate*x :=
    Profile.view_θ _ _
  have v : p.circuit.a=p.a := rfl
  have w : p.circuit.b=p.b := rfl
  rw [a] at i j
  rw [p.mark,Physical.ex,Physical.ey,v,w,←i,←j] at k
  exact k

theorem gain_eq (x : ℝ) :
    gain g x=1/((bodyAt g x).2+p.H⁻¹*atPhase (fast (bodyAt g x).1.1 (bodyAt g x).1.2)
      (p.slow.rate*x)) := by
  have k := Profile.view_speed g (g.time x)
  rw [Arc.phaseSpeed,mul_add,mul_div_cancel₀ _ (inv_ne_zero p.Hp.ne'),
    Arc.sample,Profile.view_θ,Profile.view_w] at k
  rw [gain,Profile.lapse,p.arc_speed,bodyAt,k,one_div,one_div,mul_inv]

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.projected
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.gain_eq
