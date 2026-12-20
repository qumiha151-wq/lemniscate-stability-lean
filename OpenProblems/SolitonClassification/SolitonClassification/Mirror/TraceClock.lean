import SolitonClassification.Mirror.AugmentTrace

/-! # The coefficient of the five equations is exactly the observed clock rate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

variable {p : Profile} {x : ℝ} {M : ℕ}

theorem time_eq (p : Profile) (x : ℝ) (M : ℕ) :
    markTime p x M=halfMass p M/p.slow.w x := by
  rw [markTime,markLoad,halfMass,div_mul_eq_div_div]

theorem small_eq (o : Origin p x) (b : 0<M) :
    small M (markTime p x M)=p.H⁻¹/p.slow.w x := by
  rw [small,time_eq,halfMass]
  have := p.Hp
  have := o.live
  have := span_pos b
  field_simp

theorem Origin.factor_eq (o : Origin p x) (g : p.slow.Chart) (b : 0<M) (s : ℝ) :
    markTime p x M/(traceW g x M s+small M (markTime p x M)*
      atPhase (fast (traceX g x M s) (traceY g x M s)) (phase M*s))=traceRate g x M s := by
  have e := Profile.view_speed g (sampleTime g x M s)
  rw [Arc.phaseSpeed,mul_add,mul_div_cancel₀ _ (inv_ne_zero p.Hp.ne'),o.sample] at e
  rw [small_eq o b,time_eq,traceW,div_mul_eq_mul_div,←add_div,e,
    div_div_div_cancel_right₀ o.live.ne',traceRate,Profile.clockFactor,←sampleTime,
    Profile.lapse,p.arc_speed,one_div,div_eq_mul_inv,mul_inv]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.time_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.small_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.factor_eq
