import SolitonClassification.Reflection.ReflectedHeading

/-! # The exact reflected solution on the real line -/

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

theorem arc_regular : (reflected z j).Regular :=
  ⟨continuous_iff_continuousAt.mpr fun s => (h.x_d s).continuousAt,
   continuous_iff_continuousAt.mpr fun s => (h.y_d s).continuousAt,
   continuous_iff_continuousAt.mpr fun s => (h.w_d s).continuousAt,
   continuous_const.mul continuous_id',
   continuous_iff_continuousAt.mpr fun s => (h.ψ_d s).continuousAt,h.w_pos⟩

theorem moving_c : Continuous (moving z j H) := by
  have k : Continuous (fun p : ℝ × ℝ => fast p.1 p.2) := by unfold fast L;fun_prop
  exact continuous_const.div (h.arc_regular.cw.add
    (continuous_const.mul ((reflected z j).sample_cont h.arc_regular k)))
    (fun s => (h.denominator s).ne')

theorem global_phase (p : 0<j) (s : ℝ) :
    moving z j H s*(reflected z j).phaseSpeed (small j H) s/√2=phase j := by
  have i := h.ep p
  have k := h.denominator s
  have u : (reflected z j).phaseSpeed (small j H) s=
      ((reflected z j).w s+small j H*(reflected z j).sample fast s)/small j H := by
    rw [Arc.phaseSpeed];field_simp
  have l : H/small j H=span j := by rw [small];field_simp [h.pos.ne']
  rw [u,moving,←mul_div_assoc,div_mul_cancel₀ _ k.ne',l,span_eq]
  field_simp

theorem global (p : 0<j) (s : ℝ) :
    (reflected z j).Follows (small j H) s (moving z j H s) 0 0 := by
  refine ⟨h.w_pos _,h.ep p,h.x_d _,h.y_d _,h.w_d _,?_,h.ψ_d _⟩
  rw [h.global_phase p]
  simpa only [mul_one] using! (hasDerivAt_id' s).const_mul (phase j)

end Hits

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.arc_regular
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.global
