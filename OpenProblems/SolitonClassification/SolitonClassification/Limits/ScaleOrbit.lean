import SolitonClassification.Limits.EmbeddedBranches

/-! # A change of scale between the section and the maximum of stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def rescale (s : ℝ) (z : Box) (t : ℝ) : State :=
  (s*chi z t,s*eta z t,(s/u z t)^2,1,0)

def comparePath (r s : ℝ) (z : Box) (x : ℝ) := rescale s z (r*x)

theorem rescale_load (s : ℝ) (z : Box) (t : ℝ) :
    load (M (t+crest)) (V (t+crest)) (rescale s z t)=s*force z t := by
  rw [force_eq]
  simp only [load,rescale,X,Y]
  ring

theorem rescale_period (s : ℝ) (z : Box) :
    Function.Periodic (rescale s z) cycle := by
  intro t
  simp only [rescale,chi,eta,u,at_p _ _]

theorem compare_period {r : ℝ} (i : 0<r) (s : ℝ) (z : Box) :
    Function.Periodic (comparePath r s z) (tick r) := by
  intro t
  rw [comparePath,tick,mul_add,mul_div_cancel₀ _ i.ne',rescale_period _ _ _]
  rfl

structure Scaled (r s e y : ℝ) (z : Box) : Prop extends Regular e y z where
  fast : 0<r
  ratio : 0<s
  link : e*r*s^2=1

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.compare_period
