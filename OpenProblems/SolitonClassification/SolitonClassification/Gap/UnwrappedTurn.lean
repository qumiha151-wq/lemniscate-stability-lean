import SolitonClassification.Gap.StressDirection

/-! # Exact lifted angle on an arbitrary stress support, including nonclosed supports. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential
variable {p : Circuit} (g : p.slow.Chart)

def heading (p : Circuit) (t : ℝ) := arcsin (p.slow.v t)+p.H*cumulative p.K t

include g in
theorem heading_spin (t : ℝ) : spin (heading p t)=p.slow.e t := by
  rw [heading,spin_add,p.slow.argument (g.live t)]
  rfl

include g in
theorem heading_cont : Continuous (heading p) := by
  have v : Continuous p.slow.v := continuous_iff_continuousAt.mpr fun t =>
    (p.slow.v_relative (g.live t)).continuousAt
  have k : Continuous (cumulative p.K) := continuous_iff_continuousAt.mpr fun t =>
    (cumulative_d (Pitch.cont p.dK) t).continuousAt
  exact (continuous_arcsin.comp v).add (k.const_mul _)

theorem unwrapped (t : ℝ) :
    (Physical.arc g).ψ t=heading p t-heading p 0 := by
  have b : Continuous (Physical.arc g).ψ :=
    continuous_iff_continuousAt.mpr fun s => (Physical.follows g s).dψ.continuousAt
  apply sub_eq_zero.mp
  apply Profile.unwrapped (b.sub ((heading_cont g).sub continuous_const)) _ _ t
  · simp [Physical.arc,cumulative]
  intro s
  have h : spin ((Physical.arc g).ψ s)=spin (heading p s-heading p 0) := by
    apply mul_right_cancel₀ (show p.slow.e 0≠0 by
      exact norm_ne_zero_iff.mp (by rw [p.slow.e_unit (g.live 0)];norm_num))
    rw [←Physical.direction,←heading_spin g s,←heading_spin g 0,←spin_add,sub_add_cancel]
  simp only [Pi.sub_apply]
  rw [sub_eq_add_neg,spin_add,h,←spin_add,add_neg_cancel,spin_zero]

theorem turn_value {l : ℝ} (j : p.SupportLap l) : (Physical.arc g).ψ l=Physical.turn p l := by
  have k := p.v_period j 0
  rw [zero_add] at k
  rw [unwrapped,heading,heading,k,Physical.turn_eq]
  simp [cumulative]

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.unwrapped
#print axioms ClosedSimilarity.Limits.Selected.Gap.turn_value
