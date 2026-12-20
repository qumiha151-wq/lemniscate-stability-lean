import SolitonClassification.Mirror.MarkCurvature

/-! # Measured stress and curvature at the two physical arclength marks -/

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

def relativeStress (q : Profile) (s : ℝ) := Radius.stress q.c s/q.H

def Levels (a ε : ℝ) (n : ℕ) (p : Journey) :=
  |lower p/upper p-target^2|<ε ∧ |normalizedWidth p 0-level a|<ε ∧
  |normalizedWidth p 1-level (axisValue n a)|<ε

structure Locations (a ε : ℝ) (n j : ℕ) (L : ℝ) (q : Profile) : Prop where
  stress : |q.minimumStress-target^2|<ε
  first : |relativeStress q 0-level a|<ε
  second : |relativeStress q (L/2)-level (axisValue n a)|<ε
  start : 0<q.c.k 0 ∧ q.c.v 0=0
  opposite : 0<(-1:ℝ)^j*q.c.k (L/2) ∧ q.c.v (L/2)=0

theorem Wind.locations {σ a ε : ℝ} {n N M d : ℕ} {p : Journey}
    (w : Wind σ N M d p) (e : Levels a ε n p) :
    Locations a ε n p.j p.length w.actual := by
  refine ⟨by rw [w.minimum];exact e.1,?_,?_,⟨p.k_pos,(start_crest p).2⟩,
    ⟨end_sign p,(end_crest p).2⟩⟩
  · rw [relativeStress,w.normalized,p.parameter_zero]
    exact e.2.1
  rw [relativeStress,w.normalized,←p.clock_one,Journey.parameter,p.clock.symm_apply_apply]
  exact e.2.2

theorem Run.levels {σ a ε : ℝ} {n : ℕ} {P : ℕ → Journey}
    (h : Run σ a n P) (i : 0<ε) : ∀ᶠ j in atTop, Levels a ε n (P j) := by
  filter_upwards [Metric.tendsto_nhds.mp h.ratio ε i,Metric.tendsto_nhds.mp h.at_mark ε i,
    Metric.tendsto_nhds.mp h.at_opposite ε i] with j x y z
  simp only [Real.dist_eq] at x y z
  exact ⟨x,y,z⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Wind.locations
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Run.levels
