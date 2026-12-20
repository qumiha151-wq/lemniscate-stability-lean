import SolitonClassification.Mirror.HalfLift

/-! # Time change and initial stress rescaling of the physical path -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

variable {p : Profile} (g : p.slow.Chart) (x : ℝ) (M : ℕ)

def traceX (s : ℝ) := (Profile.viewArc g).x (sampleTime g x M s)
def traceY (s : ℝ) := (Profile.viewArc g).y (sampleTime g x M s)
def traceW (s : ℝ) := (Profile.viewArc g).w (sampleTime g x M s)/p.slow.w x
def traceAngle (s : ℝ) := (Profile.viewArc g).ψ (sampleTime g x M s)-(Profile.viewArc g).ψ x
def traceRate (s : ℝ) := halfMass p M*Profile.clockFactor g (g.time.symm x) (halfMass p M*s)

theorem sample_d (s : ℝ) : HasDerivAt (sampleTime g x M)
    ((p.slow.speed (sampleTime g x M s))⁻¹*halfMass p M) s := by
  simpa only [Function.comp_def,mul_one] using!
    (Profile.time_rate g (g.time.symm x) (halfMass p M*s)).comp s
      ((hasDerivAt_id' s).const_mul (halfMass p M))

theorem traceW_pos (s : ℝ) : 0<traceW g x M s := by
  rw [traceW,Profile.view_w];exact div_pos (g.live _) (g.live _)

theorem retrace (s : ℝ) :
    traceRate g x M s=p.lapse (sampleTime g x M s)*
       ((p.slow.speed (sampleTime g x M s))⁻¹*halfMass p M) := by
  rw [traceRate,Profile.clockFactor,←sampleTime];ring

variable {x}
theorem Origin.sample (o : Origin p x) (f : ℝ → ℝ → Wave) (s : ℝ) :
    (Profile.viewArc g).sample f (sampleTime g x M s)=
      atPhase (f (traceX g x M s) (traceY g x M s)) (phase M*s) := by
  rw [Arc.sample,sampleTime,Profile.sample_at g (o.phase_section g),←mul_assoc,phase_at_mass]
  rfl

theorem Origin.free (o : Origin p x) (t : ℝ) :
    (Profile.viewArc g).Follows p.H⁻¹ t (p.lapse t) 0 0 := by
  have k := Physical.follows (p.transfer g) t
  have a : p.circuit.a=1 := o.pure.2
  have b : p.circuit.b=0 := o.pure.1
  simpa only [p.mark,Physical.ex,Physical.ey,a,b,sub_self,neg_zero,zero_mul,add_zero] using! k

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.sample_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.sample
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.free
