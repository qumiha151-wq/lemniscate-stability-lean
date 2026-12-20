import SolitonClassification.Reflection.MeasuredRemainder

/-! # Continuity at the two reflection endpoints -/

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

namespace Hits
variable {j : ℕ} {z : ℝ → State} {t H s : ℝ} (h : Hits t H j z)

include h

theorem sample {f : ℝ → ℝ → Wave}
    (i : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    ContinuousOn ((asArc z j).sample f) (Icc 0 1) := by
  have k := i.comp_continuousOn h.ode.continuous.fst
  have d : Continuous (fun s : ℝ => ((phase j*s:ℝ):AddCircle cycle)) :=
    (AddCircle.continuous_mk' cycle).comp (continuous_const.mul continuous_id')
  exact k.eval d.continuousOn

theorem parts {f : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → Wave}
    (r : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (i : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (u : Continuous (fun p : ℝ × ℝ => G p.1 p.2)) (ε : ℝ) :
    ContinuousOn (fun s => (z s).2.1.1*f (z s).1.1 (z s).1.2+
      ε*(asArc z j).sample F s+ε^2/(z s).2.1.1*(asArc z j).sample G s) (Icc 0 1) := by
  have c := h.ode.continuous
  have k := c.snd.fst.fst
  exact ((k.mul (r.comp_continuousOn c.fst)).add
    (continuousOn_const.mul (h.sample i))).add
      ((continuousOn_const.div k (fun _ v => (h.wp v).ne')).mul (h.sample u))

theorem budget_c : ContinuousOn (budget z j H) (Icc 0 1) := by
  have a := h.parts (f:=f₀) (F:=f₁) (G:=f₂) (by unfold f₀;fun_prop)
    (by unfold f₁;fun_prop) (by unfold f₂ Quad.val;fun_prop) (small j H)
  have b := h.parts (f:=g₀) (F:=g₁) (G:=g₂) (by unfold g₀;fun_prop)
    (by unfold g₁;fun_prop) (by unfold g₂ Quad.val;fun_prop) (small j H)
  have c := h.ode.continuous
  have d := (spin_c.comp_continuousOn (c.snd.fst.snd.const_mul 2)).mul
    ((Complex.continuous_ofReal.comp_continuousOn a).add
      ((Complex.continuous_ofReal.comp_continuousOn b).mul_const Complex.I))
  exact (Complex.continuous_im.comp_continuousOn d).sub
    (continuousOn_const.mul c.snd.snd)

end Hits

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.budget_c
