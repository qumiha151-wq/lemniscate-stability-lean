import SolitonClassification.Reflection.EndpointIdentity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Sine normalized at the limiting angle without a singular denominator -/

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

theorem sinc_smooth : ContDiff ℝ ∞ Real.sinc := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x=0
  · subst x
    obtain ⟨p,h⟩ := Real.analyticAt_sin (x:=0)
    rw [sinc_eq_dslope]
    exact (show AnalyticAt ℝ (dslope sin 0) 0 from
      ⟨_,h.has_fpower_series_dslope_fslope⟩).contDiffAt
  have k : ContDiffAt ℝ ∞ (fun t => sin t/t) x :=
    contDiffAt_id.sin.div contDiffAt_id h
  exact k.congr_of_eventuallyEq ((eventually_ne_nhds h).mono fun _ p => sinc_of_ne_zero p)

def reg (ψ : ℝ) := Real.sinc (2*ψ-π)

theorem reg_cd : ContDiff ℝ ∞ reg :=
  sinc_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun ψ : ℝ => 2*ψ-π))

theorem reg_quarter : reg (π/2)=1 := by
  rw [reg,show 2*(π/2)-π=0 by ring,sinc_zero]

theorem sine_reg (ψ : ℝ) : sin (2*ψ)= -(2*ψ-π)*reg ψ := by
  rw [reg]
  by_cases k : 2*ψ-π=0
  · rw [sub_eq_zero.mp k,sin_pi,sub_self,neg_zero,zero_mul]
  rw [sinc_of_ne_zero k,sin_sub_pi]
  field_simp

theorem Hits.scaled {j : ℕ} {z : ℝ → State} {t H : ℝ} (h : Hits t H j z) (p : 0<j) :
    (2*(z 1).2.1.2-π)*reg (z 1).2.1.2*(-Hits.realEnd j H (z 1))=
      small j H^2*(z 1).2.2 := by
  rw [←h.correction p,sine_reg];ring

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.sinc_smooth
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.scaled
