import SolitonClassification.Limits.PhaseAgreement

/-! # An identical angular velocity fixes a single rotation of the Frenet frames -/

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

theorem tangent :
    ∃ ρ : ℂ, ‖ρ‖=1 ∧ ∀ t, p.slow.T (g.time t)=ρ*q.slow.T (k.time t) := by
  let f := p.slow.T ∘ g.time
  let h := q.slow.T ∘ k.time
  have n (t : ℝ) : h t≠0 := norm_ne_zero_iff.mp ((q.slow.unit _).trans_ne one_ne_zero)
  have l : p.slow.h=q.slow.h := congrArg (·^2) a.scale
  have d (t : ℝ) : HasDerivAt (f/h) 0 t := by
    apply (((p.slow.dT _).scomp t (g.time_d _)).div
      ((q.slow.dT _).scomp t (k.time_d _)) (n t)).congr_deriv
    rw [l,a.curvature,a.clock,Complex.real_smul,Complex.real_smul]
    simp only [Function.comp_apply]
    ring
  refine ⟨(f/h) 0,by simp [f,h,p.slow.unit,q.slow.unit],fun t => ?_⟩
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) t 0
  exact (div_eq_iff (n t)).mp e

theorem translated (t : ℝ) : p.arcAt (g.time t)-q.arcAt (k.time t)=
    p.arcAt (g.time 0)-q.arcAt (k.time 0) := by
  have d (s : ℝ) : HasDerivAt ((p.arcAt ∘ g.time)-(q.arcAt ∘ k.time)) 0 s := by
    apply (((p.arcAt_d _).comp s (g.time_d _)).sub
      ((q.arcAt_d _).comp s (k.time_d _))).congr_deriv
    rw [a.clock,a.scale,sub_self]
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) t 0

end Agreement

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Agreement.tangent
#print axioms ClosedSimilarity.Limits.Phased.Agreement.translated
