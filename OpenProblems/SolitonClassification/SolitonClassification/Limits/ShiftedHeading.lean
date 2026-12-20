import SolitonClassification.Limits.ShiftedClock

/-! # The phase integral gives exactly the physical change in heading at each start -/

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

def origin (d : ℝ) := (viewArc g).ψ (atTime g d 0)
def relative (d t : ℝ) := (viewArc g).ψ (atTime g d t)-origin g d

theorem heading_rate (t : ℝ) :
    HasDerivAt (relative g d) (scan p.slow.rate (Response.twist ∘ slowData g d) t) t := by
  let x := atTime g d t
  have m := Physical.follows (p.transfer g) x
  apply (((m.dψ).comp t (time_rate g d t)).sub_const (origin g d)).congr_deriv
  change p.lapse x*((viewArc g).sample B₂ x/2)*(p.slow.speed x)⁻¹=_
  rw [scan,Function.comp_apply,data_at g b,twist_at,Arc.sample,clockFactor]
  unfold x
  rw [sample_at g b];ring

theorem relative_eq :
    Response.turn p.slow.rate (slowData g d)=relative g d := by
  have i (t : ℝ) := cumulative_d (scan_c p.slow.rate
    (twist_cd.continuous.comp (data_c g b))) t
  have z (t : ℝ) : HasDerivAt (Response.turn p.slow.rate (slowData g d)-relative g d) 0 t := by
    simpa only [sub_self] using! (i t).sub (heading_rate g b t)
  funext t
  have h := is_const_of_deriv_eq_zero (fun x => (z x).differentiableAt)
    (fun x => (z x).deriv) t 0
  rw [Pi.sub_apply,Pi.sub_apply,show relative g d 0=0 from sub_self _,
    show Response.turn p.slow.rate (slowData g d) 0=0 by
      simp [Response.turn,sumTo,cumulative],sub_zero] at h
  exact sub_eq_zero.mp h

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.heading_rate
#print axioms ClosedSimilarity.Limits.Profile.relative_eq
