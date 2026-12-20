import SolitonClassification.Reflection.GraphConvergence

/-! # Reading an exact finite-frequency arc from the augmented equation -/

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

def asArc (z : ℝ → State) (j : ℕ) : Arc where
  x s := (z s).1.1
  y s := (z s).1.2
  w s := (z s).2.1.1
  θ s := phase j*s
  ψ s := (z s).2.1.2

def small (j : ℕ) (H : ℝ) := H/span j

def speedDen (z : ℝ → State) (j : ℕ) (H s : ℝ) :=
  (asArc z j).w s+small j H*(asArc z j).sample fast s

def factor (z : ℝ → State) (j : ℕ) (H s : ℝ) := H/speedDen z j H s

namespace Hits
variable {j : ℕ} {z : ℝ → State} {t H s : ℝ} (h : Hits t H j z)
include h

theorem ode : readFive.Solves field region j (H,small j H) (initial t) z := by
  have k := h.solves
  rw [Flight,scales_finite] at k
  exact k

theorem wp (a : s∈Icc (0:ℝ) 1) : 0<(z s).2.1.1 := (h.ode.domain s a).1

theorem den_pos (a : s∈Icc (0:ℝ) 1) : 0<speedDen z j H s := by
  have q := (h.ode.domain s a).2 (mem_range_self ((phase j*s:ℝ):AddCircle cycle))
  exact q

theorem step (a : s∈Icc (0:ℝ) 1) :
    HasDerivWithinAt z (actual (factor z j H s) (z s).1.1 (z s).1.2 (z s).2.1.1 (z s).2.1.2
      (phase j*s)) (Icc 0 1) s := by
  have v := h.ode.derivative s a
  have e := at_count j H (small j H) (z s).1.1 (z s).1.2 (z s).2.1.1 (z s).2.1.2 (z s).2.2 s
    (h.ode.domain s a)
  exact e ▸ v

end Hits

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.step
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.den_pos
