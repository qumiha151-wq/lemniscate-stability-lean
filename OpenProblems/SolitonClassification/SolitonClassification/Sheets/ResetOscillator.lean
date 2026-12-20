import SolitonClassification.Sheets.MagnifiedArc

/-! # Reset the oscillator at any zero, with its signed velocity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

theorem translated_start {y : ℝ} (e : V y=1) (t : ℝ) :
    M (t+y)=M t ∧ V (t+y)=V t := by
  obtain ⟨n,rfl⟩ := full_period e
  rw [←zsmul_eq_mul]
  exact ⟨M_p.zsmul n t,V_p.zsmul n t⟩

theorem Zero.reset {θ : ℝ} (h : Zero θ) (t : ℝ) :
    M (t+(θ+crest))=atPhase vW θ*M t ∧ V (t+(θ+crest))=atPhase vW θ*V t := by
  rcases h.unit with e|e
  · rw [e,one_mul,one_mul]
    rw [at_v] at e
    exact translated_start e t
  rw [e,neg_one_mul,neg_one_mul]
  rw [at_v] at e
  have z := translated_start (y:=θ+crest+span)
    (by rw [span,(half_motion (θ+crest)).2,e,neg_neg]) t
  rw [←add_assoc,span,(half_motion _).1,(half_motion _).2] at z
  exact ⟨by linarith [z.1],by linarith [z.2]⟩

theorem sign_sq {v : ℝ} (e : Sign v) : v^2=1 := sq_eq_one_iff.mpr e

theorem Zero.wave {θ : ℝ} (h : Zero θ) (t : ℝ) :
    wave (t+(θ+crest))=(M t:ℂ)^2-Complex.I*(↑(atPhase vW θ)*↑(V t)) := by
  rw [Limits.wave,(h.reset t).1,(h.reset t).2,Complex.ofReal_mul,Complex.ofReal_mul,
    mul_pow,←Complex.ofReal_pow,sign_sq h.unit,Complex.ofReal_one,one_mul]

theorem reset_sign (θ : ℝ) : atPhase vW (θ+span)= -atPhase vW θ := by
  rw [span,←flip_at,flip_v,at_neg]

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Zero.reset
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Zero.wave
