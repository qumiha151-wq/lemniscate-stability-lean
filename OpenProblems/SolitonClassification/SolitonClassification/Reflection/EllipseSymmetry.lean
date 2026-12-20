import SolitonClassification.Reflection.EllipseRadius

/-! # Reflection and the half-turn in the limiting mass parameter -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Oval

variable {a : ℝ} (b : 0<a)
include b

theorem recovered (H : ℝ) : elapsed a (anomaly a H)=H := by
  obtain ⟨g,e⟩ := elapsed_iso b
  rw [order e,←e,g.apply_symm_apply]

theorem anomaly_neg (H : ℝ) : anomaly a (-H)= -anomaly a H := by
  have w : elapsed a (-anomaly a H)= -H := by
    calc
      _= -elapsed a (anomaly a H) := by rw [elapsed,elapsed,sin_neg,cos_neg];ring
      _= -H := by rw [recovered b]
  rw [←w,at_mass b]

theorem anomaly_step (H : ℝ) :
    anomaly a (H+2*quarterMass a)=anomaly a H+π := by
  have w : elapsed a (anomaly a H+π)=H+2*quarterMass a := by
    calc
      _= elapsed a (anomaly a H)+2*quarterMass a := by
        rw [elapsed,elapsed,sin_add_pi,cos_add_pi,quarterMass];ring
      _= _ := by rw [recovered b]
  rw [←w,at_mass b]

theorem trace_neg (s : ℝ) : trace a (-s)= -conj (trace a s) := by
  simp only [trace,mul_neg,anomaly_neg b,ellipse,sin_neg,cos_neg,map_sub,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

theorem trace_step (s : ℝ) : trace a (s+2)= -trace a s := by
  rw [trace,show quarterMass a*(s+2)=quarterMass a*s+2*quarterMass a by ring,
    anomaly_step b,trace,ellipse,ellipse,sin_add_pi,cos_add_pi]
  push_cast
  ring

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.trace_neg
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.trace_step
