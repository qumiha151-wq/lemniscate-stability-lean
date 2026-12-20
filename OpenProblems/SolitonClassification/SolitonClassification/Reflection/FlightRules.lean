import SolitonClassification.Reflection.PhysicalArc

/-! # The oscillator phase and the unforced physical equations -/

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

theorem factor_pos (a : s∈Icc (0:ℝ) 1) : 0<factor z j H s := div_pos h.pos (h.den_pos a)
theorem ep (p : 0<j) : 0<small j H := div_pos h.pos (span_pos p)

theorem phase_eq (p : 0<j) (a : s∈Icc (0:ℝ) 1) :
    factor z j H s*(asArc z j).phaseSpeed (small j H) s/√2=phase j := by
  have i := h.ep p
  have k := h.den_pos a
  have u : (asArc z j).phaseSpeed (small j H) s=speedDen z j H s/small j H := by
    rw [Arc.phaseSpeed,speedDen];field_simp
  have l : H/small j H=span j := by
    rw [small];field_simp [h.pos.ne']
  rw [u,factor,←mul_div_assoc,div_mul_cancel₀ _ k.ne',l,span_eq]
  field_simp

theorem follows (p : 0<j) (a : s∈Ioo (0:ℝ) 1) :
    (asArc z j).Follows (small j H) s (factor z j H s) 0 0 := by
  have u := Ioo_subset_Icc_self a
  have v := (h.step u).hasDerivAt (Icc_mem_nhds a.1 a.2)
  refine ⟨h.wp u,h.ep p,?_,?_,?_,?_,?_⟩
  · rw [add_zero];exact v.fst.fst
  · rw [add_zero];exact v.fst.snd
  · exact v.snd.fst.fst
  · rw [h.phase_eq p u]
    simpa only [mul_one] using! (hasDerivAt_id' s).const_mul (phase j)
  exact v.snd.fst.snd

end Hits

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.follows
