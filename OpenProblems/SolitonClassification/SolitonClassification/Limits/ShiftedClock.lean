import SolitonClassification.Limits.PhaseOrigins

/-! # The slow data used by the contrast test are genuine body measurements -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected Selected.Response Branch Phased
namespace Profile
variable {p : Profile} (g : p.slow.Chart)
variable {d : ℝ} (b : p.SectionAt d)
include b

theorem sample_at (t : ℝ) (f : Wave) :
    atPhase f ((viewArc g).θ (atTime g d t))=atPhase f (p.slow.rate*t) := by
  rw [atTime,view_θ,b f t]

omit b in
theorem position_at (d t : ℝ) :
    coord (shiftState g d t)=
      ((viewArc g).x (atTime g d t),(viewArc g).y (atTime g d t)) := by
  rw [view_x,view_y];rfl

omit b in
theorem height_at (d t : ℝ) :
    Phased.W (shiftState g d t)=(viewArc g).w (atTime g d t) := by
  rw [view_w];rfl

theorem denominator_at (t : ℝ) :
    denominator p.H⁻¹ (p.slow.rate*t) (shiftState g d t)=
      √(p.slow.w (atTime g d t))*p.slow.speed (atTime g d t) := by
  rw [Response.denominator,Response.wave,position_at,height_at,←sample_at g b,←view_speed,Arc.phaseSpeed,
    Arc.sample,mul_add,mul_div_cancel₀ _ (inv_ne_zero p.Hp.ne')]

theorem data_at (t : ℝ) :
    slowData g d t=body ((viewArc g).x (atTime g d t)) ((viewArc g).y (atTime g d t))
      ((viewArc g).w (atTime g d t)) (clockFactor g d t) := by
  rw [slowData,track,localState,body,position_at,height_at,denominator_at g b,clockFactor,
    lapse,p.arc_speed,one_div,mul_inv]

theorem data_c : Continuous (slowData g d) := by
  have c := Physical.regular (p.transfer g)
  have i : Continuous (atTime g d) := g.time.continuous.comp (continuous_id'.add_const d)
  rw [funext (data_at g b)]
  exact ((c.cx.comp i).prodMk (c.cy.comp i)).prodMk ((c.cw.comp i).prodMk (clockFactor_c g d))

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.sample_at
#print axioms ClosedSimilarity.Limits.Profile.denominator_at
#print axioms ClosedSimilarity.Limits.Profile.data_at
#print axioms ClosedSimilarity.Limits.Profile.data_c
