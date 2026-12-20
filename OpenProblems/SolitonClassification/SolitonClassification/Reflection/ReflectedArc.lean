import SolitonClassification.Reflection.PeriodicJoin

/-! # The reflected arc and its exact lifted heading change -/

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

def reflected (z : ℝ → State) (j : ℕ) : Arc where
  x := Glue.lift (asArc z j).x (-1) 0
  y := Glue.lift (asArc z j).y 1 0
  w := Glue.lift (asArc z j).w 1 0
  θ s := phase j*s
  ψ := Glue.lift (asArc z j).ψ (-1) (z 1).2.1.2

def moving (z : ℝ → State) (j : ℕ) (H s : ℝ) :=
  H/((reflected z j).w s+small j H*(reflected z j).sample fast s)

namespace Hits
variable {j : ℕ} {z : ℝ → State} {t H : ℝ} (h : Hits t H j z)
include h

theorem x_match : Glue.Matches (reflected z j).x (asArc z j).x (-1) 0 := by
  apply Glue.match_lift <;> simp [asArc,h.ode.init,initial,h.hit]

omit h in
theorem y_match (z : ℝ → State) (j : ℕ) :
    Glue.Matches (reflected z j).y (asArc z j).y 1 0 :=
  Glue.match_lift (by ring) (by ring)

omit h in
theorem w_match (z : ℝ → State) (j : ℕ) :
    Glue.Matches (reflected z j).w (asArc z j).w 1 0 :=
  Glue.match_lift (by ring) (by ring)

theorem ψ_match :
    Glue.Matches (reflected z j).ψ (asArc z j).ψ (-1) (z 1).2.1.2 := by
  apply Glue.match_lift
  · simp [asArc,h.ode.init,initial]
  change -1*(z 1).2.1.2+2*(z 1).2.1.2=(z 1).2.1.2
  ring

theorem heading_step (s : ℝ) :
    (reflected z j).ψ (s+2)=(reflected z j).ψ s+rotation z := h.ψ_match.step s

theorem sample_eq (f : ℝ → ℝ → Wave) {s : ℝ} (e : s∈Icc (0:ℝ) 1) :
    (reflected z j).sample f s=(asArc z j).sample f s := by
  rw [Arc.sample,h.x_match.agrees e,(y_match z j).agrees e]
  rfl

theorem moving_eq {s : ℝ} (e : s∈Icc (0:ℝ) 1) :
    moving z j H s=factor z j H s := by
  rw [moving,(w_match z j).agrees e,h.sample_eq _ e];rfl

end Hits

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.x_match
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.heading_step
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.moving_eq
