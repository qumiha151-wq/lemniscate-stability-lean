import SolitonClassification.Mirror.ParameterLimits

/-! # Local uniqueness identifies both measured parameters with a fixed shooting branch -/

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

def rootBranch {σ a : ℝ} {N : ℕ} (h : Sign σ) (i : Axis a) (j : 0<N) :=
  Classical.choose (construct h i (show 0<2*N by omega))

def ExactLabel (σ a : ℝ) (N M : ℕ) (p : Profile) (x : ℝ) :=
  0<M ∧ ∀ (h : Sign σ) (i : Axis a) (j : 0<N),
    markRatio p x=(rootBranch h i j M).t ∧ markTime p x M=(rootBranch h i j M).H

def Located (σ : ℝ) (N M : ℕ) (p : Profile) (x : ℝ) :=
  ∃ a, Axis a ∧ |p.slow.w x-level a|<margin ∧ ExactLabel σ a N M p x

theorem ExactLabel.identify {σ a : ℝ} {N M : ℕ} {p q : Profile} {x y : ℝ}
    (h : Sign σ) (i : Axis a) (j : 0<N) (o : Origin p x) (v : Origin q y)
    (b : ExactLabel σ a N M p x) (c : ExactLabel σ a N M q y) :
    Equivalent p q := by
  obtain ⟨l,r⟩ := b.2 h i j
  obtain ⟨s,t⟩ := c.2 h i j
  exact o.identified v b.1 (l.trans s.symm) (r.trans t.symm)

theorem Located.exact_of_near {σ a : ℝ} {N M : ℕ} {p : Profile} {x : ℝ}
    (b : Located σ N M p x) (i : Axis a) (k : |p.slow.w x-level a|<margin) :
    ExactLabel σ a N M p x := by
  obtain ⟨t,u,l,f⟩ := b
  rwa [equal_axis i u le_rfl k l]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.ExactLabel.identify
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Located.exact_of_near
