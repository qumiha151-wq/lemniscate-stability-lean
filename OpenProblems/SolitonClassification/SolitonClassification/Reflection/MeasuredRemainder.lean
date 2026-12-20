import SolitonClassification.Reflection.FlightRules

/-! # The fifth coordinate integrates the imaginary part of the exact remainder -/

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

theorem part (j : ℕ) (z : ℝ → State) (s : ℝ) :
    ((asArc z j).remainder s).im=
      atPhase (signal (z s).1.1 (z s).1.2 (z s).2.1.2) (phase j*s) := by
  rw [Arc.remainder,spin_eq,signal,at_add,at_scale,at_scale]
  simp only [Arc.sample,asArc,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

def budget (z : ℝ → State) (j : ℕ) (H s : ℝ) :=
  ((asArc z j).argument (small j H) s).im-(small j H)^2*(z s).2.2

include h

theorem budget_d (p : 0<j) (a : s∈Ioo (0:ℝ) 1) :
    HasDerivAt (budget z j H) 0 s := by
  have v := (h.step (Ioo_subset_Icc_self a)).hasDerivAt (Icc_mem_nhds a.1 a.2)
  have q := (asArc z j).unforced (h.follows p a) rfl rfl
  have k := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s q
  have w : HasDerivAt (fun u => (z u).2.2)
      (factor z j H s/(z s).2.1.1*atPhase (signal (z s).1.1 (z s).1.2 (z s).2.1.2)
        (phase j*s)) s := v.snd.snd
  apply (k.sub (w.const_mul ((small j H)^2))).congr_deriv
  simp only [Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,part]
  simp only [asArc]
  ring

end Hits

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.budget_d
