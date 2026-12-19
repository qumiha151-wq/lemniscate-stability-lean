import SolitonClassification.Limits.SectionOutputs

/-! # The moving extrema in the new coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Fitted
variable {p : Profile} {g : p.slow.Chart} {r : ArcData} (a : Fitted g r)
include a

theorem stress (x : ℝ) :
    p.slow.w (g.time x)=(relativeScale g/u r.z (p.slow.rate*x))^2 :=
  congrArg W (congrFun a.agrees x)

theorem peak_parameter :
    ∃ x, relativeScale g=u r.z x := by
  let t := g.time.symm 0
  have j := a.stress t
  rw [show g.time t=0 from g.time.apply_symm_apply 0,p.slow_peak] at j
  have z := (sq_eq_sq₀ (div_pos (rel_pos g) (a.scaled.up (p.slow.rate*t))).le one_pos.le).mp
    (j.symm.trans (one_pow 2).symm)
  exact ⟨_,(div_eq_one_iff_eq (a.scaled.up _).ne').mp z⟩

theorem low_parameter :
    ∃ y, p.minimumStress=(relativeScale g/u r.z y)^2 := by
  obtain ⟨t,_,i,_⟩ := p.least_stress
  have j := a.stress (g.time.symm t)
  rw [g.time.apply_symm_apply,i] at j
  exact ⟨_,j⟩

theorem peak_size : r.e*p.H*relativeScale g^2=√2 := by
  rw [a.param,relativeScale,Real.sq_sqrt (g.live _).le,section_identity]

theorem scale_lower : 1/2≤relativeScale g := by
  obtain ⟨t,j⟩ := a.peak_parameter
  rw [j];exact r.regular.first t

end Fitted

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Fitted.peak_parameter
#print axioms ClosedSimilarity.Limits.Branch.Fitted.low_parameter
#print axioms ClosedSimilarity.Limits.Branch.Fitted.peak_size
