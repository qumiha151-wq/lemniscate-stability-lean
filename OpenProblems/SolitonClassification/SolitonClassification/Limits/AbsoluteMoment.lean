import SolitonClassification.Limits.HalfWave

/-! # The exact total absolute curvature of one quartic cycle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open BernoulliGeometry

theorem abs_integral_half : (∫ s in (0:ℝ)..cycle/2, |M s|)=π/2 := by
  let f (x : ℝ) := cumulative (fun s => |M s|) (arc x)+arctan (cos x)
  have d (x : ℝ) (i : x∈Icc (0:ℝ) π) : HasDerivAt f 0 x := by
    apply (((cumulative_d M_c.abs _).comp x (arc_deriv x)).add
      ((hasDerivAt_arctan _).comp x (hasDerivAt_cos x))).congr_deriv
    have h := sin_nonneg_of_nonneg_of_le_pi i.1 i.2
    rw [M,angle_arc,height,abs_of_nonneg (div_nonneg h (root_pos _).le),speed,←root_sq]
    have p := root_pos x
    field_simp
    ring
  have e := derivative_increment (f:=f) (A:=0) pi_pos.le
    (fun x i => ⟨0,d x i,by simp⟩)
  rw [increment,zero_mul,abs_nonpos_iff,sub_eq_zero] at e
  have m := arc_shift_pi 0
  rw [zero_add,arc_zero,zero_add] at m
  simp only [f,m,cumulative,arc_zero,intervalIntegral.integral_same,cos_pi,
    arctan_neg,arctan_one,cos_zero,zero_add] at e
  linarith

theorem abs_integral_cycle : (∫ s in (0:ℝ)..cycle, |M s|)=π := by
  have i := abs_half.intervalIntegral_add_eq (cycle/2) 0
  rw [zero_add,show cycle/2+cycle/2=cycle by ring,abs_integral_half] at i
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (M_c.abs.intervalIntegrable (μ:=volume) 0 (cycle/2))
    (M_c.abs.intervalIntegrable (cycle/2) cycle),abs_integral_half,i]
  ring

def deviation (s : ℝ) := ∫ t in (0:ℝ)..s, (|M t|-π/cycle)

theorem deviation_d (s : ℝ) : HasDerivAt deviation (|M s|-π/cycle) s :=
  cumulative_d (M_c.abs.sub continuous_const) _

theorem deviation_p : Function.Periodic deviation cycle := by
  intro t
  have c : Continuous (fun s => |M s|-π/cycle) := M_c.abs.sub continuous_const
  have p : Function.Periodic (fun s => |M s|-π/cycle) cycle :=
    fun s => by simp only [M_p s]
  rw [deviation,deviation,←intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ:=volume) 0 t) (c.intervalIntegrable t (t+cycle)),
    p.intervalIntegral_add_eq t 0,zero_add,
    intervalIntegral.integral_sub (a:=0) (b:=cycle) (f:=fun s => |M s|)
      (M_c.abs.intervalIntegrable (μ:=volume) 0 cycle) intervalIntegrable_const,
    abs_integral_cycle,intervalIntegral.integral_const,smul_eq_mul,sub_zero,
    mul_div_cancel₀ _ cycle_pos.ne',sub_self,add_zero]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.abs_integral_cycle
#print axioms ClosedSimilarity.Limits.deviation_p
