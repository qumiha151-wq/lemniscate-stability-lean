import SolitonClassification.Limits.ObservableRatio

/-! # The initial complex correction on a phase section, smooth up to zero inverse stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased

def anchor (q : ℝ) (v : ℝ × State) : ℂ :=
  (coreRe v.1 (coord v.2).1 (coord v.2).2 (Phased.W v.2) 0:ℂ)+
    (coreIm v.1 (coord v.2).1 (coord v.2).2 (Phased.W v.2) 0:ℂ)*Complex.I+
    ((v.1^2*gauge q:ℝ):ℂ)

theorem anchor_cd (q : ℝ) {v : ℝ × State} (h : 0<Phased.W v.2) :
    ContDiffAt ℝ ω (anchor q) v := by
  have c : ContDiffAt ℝ ω (fun p : ℝ × State => coord p.2) v :=
    (coord_smooth h).comp v contDiffAt_snd
  have a := c.fst
  have b := c.snd
  have i : Phased.W v.2≠0 := h.ne'
  have d : ContDiffAt ℝ ω (fun p : ℝ × State => Phased.W p.2) v := by
    unfold Phased.W;fun_prop
  have liftR {f : ℝ × State → ℝ} (i : ContDiffAt ℝ ω f v) :
      ContDiffAt ℝ ω (fun p => (f p:ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v i
  unfold anchor
  simp only [coreRe,coreIm,f₀,g₀,f₁,g₁,f₂,g₂,Quad.val,at_add,at_scale]
  refine ((liftR ?_).add ((liftR ?_).mul contDiffAt_const)).add (liftR ?_) <;>
    fun_prop (disch:=assumption)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.anchor_cd
