import SolitonClassification.Limits.Oval

/-! # The universal speed and a periodic primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits


open ClosedSimilarity.BernoulliGeometry


/-- The universal limiting speed. This constant uses the same clock as
the known sharp bending integral of the lemniscate. -/
def γ := 4*π/cycle^2

theorem γ_pos : 0<γ := by have := cycle_pos;unfold γ;positivity

theorem M_energy : (∫ s in (0:ℝ)..cycle, M s^2)=cycle*γ := by
  have w := Minimum.lemniscate_product
  rw [Turning.Physical.bending] at w
  simp_rw [Minimum.lemniscate.positionCurvature_eq] at w
  change cycle*(∫ s in (0:ℝ)..cycle, (3*M s)^2)=36*π at w
  simp_rw [mul_pow,intervalIntegral.integral_const_mul] at w
  rw [γ]
  rw [show cycle*(4*π/cycle^2)=4*π/cycle by field_simp [cycle_pos],eq_div_iff cycle_pos.ne']
  linarith

def excess (s : ℝ) := ∫ t in (0:ℝ)..s, (M t^2-γ)

theorem excess_d (s : ℝ) : HasDerivAt excess (M s^2-γ) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((M_c.pow 2).sub continuous_const |>.intervalIntegrable 0 s)
    ((M_c.pow 2).sub continuous_const).aestronglyMeasurable.stronglyMeasurableAtFilter
    ((M_c.pow 2).sub continuous_const).continuousAt

theorem excess_p : Function.Periodic excess cycle := by
  intro t
  have h : Continuous (fun s => M s^2-γ) := ((M_c.pow 2).sub (continuous_const (y:=γ)))
  have j : Function.Periodic (fun s => M s^2-γ) cycle :=
    fun s => by simp only [M_p s]
  rw [excess,excess,←intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (μ:=volume) 0 t) (h.intervalIntegrable t (t+cycle)),
    j.intervalIntegral_add_eq t 0,zero_add,
    intervalIntegral.integral_sub (a:=0) (b:=cycle) (f:=fun s => M s^2) ((M_c.pow 2).intervalIntegrable (μ:=volume) 0 cycle) intervalIntegrable_const,
    M_energy,intervalIntegral.integral_const,smul_eq_mul,sub_zero,sub_self,add_zero]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.M_energy
#print axioms ClosedSimilarity.Limits.excess_p
