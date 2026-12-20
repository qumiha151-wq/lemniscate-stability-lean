import SolitonClassification.Limits.CenteredFlux

/-! # Smooth dependence of the centered signal on all slow data with positive stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Averaging

theorem core_cd {p : Input} (h : height p≠0) :
    ContDiffAt ℝ ω (fun v : Input =>
      observation v.1.1.1.1 v.1.1.1.2 ((height v:ℂ)⁻¹)) p := by
  have c : ContDiffAt ℝ ω (fun v : Input => (height v:ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (by fun_prop)
  apply observation_cd.contDiffAt.comp p
    (f:=fun v : Input => (v.1.1.1,(height v:ℂ)⁻¹))
  exact ContDiffAt.prodMk (by fun_prop) (c.inv (Complex.ofReal_ne_zero.mpr h))

theorem flux_cd (q : ℝ) {p : Input} (h : height p≠0) :
    ContDiffAt ℝ ω (flux q) p := by
  have a : ContDiffAt ℝ ω (fun v : Input => embed (B₂ v.1.1.1.1 v.1.1.1.2)) p := by
    unfold B₂ R L
    fun_prop
  obtain ⟨b,c⟩ := errors_cd h
  have d := (embed.contDiff.contDiffAt.comp p b).add
    ((embed.contDiff.contDiffAt.comp p c).const_smul Complex.I)
  exact mult_cd.contDiffAt.smul (((core_cd h).add
    (a.const_smul ((gauge q:ℂ)*Complex.I))).add d)

theorem strict (q ψ : ℝ) : HasStrictFDerivAt (flux q)
    (fderiv ℝ (flux q) (base q ψ)) (base q ψ) :=
  (flux_cd q (p:=base q ψ) one_ne_zero).hasStrictFDerivAt (by norm_num)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.core_cd
#print axioms ClosedSimilarity.Limits.Selected.Response.flux_cd
#print axioms ClosedSimilarity.Limits.Selected.Response.strict
