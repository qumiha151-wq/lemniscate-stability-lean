import Migration.ClockworkTransfer

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

/-- Split the driving term into its mean and the derivative of a
periodic primitive. A full turn costs twice the excursion to any point.
The mean and the excursion share one square budget. -/
theorem drift_split {W g : ℝ → ℝ} {d G : ℝ}
    (pw : Function.Periodic W period) (cg : Continuous g)
    (dw : ∀ x, HasDerivAt W (d + g x) x)
    (budget : (∫ x in (0:ℝ)..period, (g x)^2) ≤ period * G^2) (x : ℝ) :
    d^2 + (2*(W x-W 0)/period)^2 ≤ G^2 := by
  let v := fun y => d + g y
  have cv : Continuous v := continuous_const.add cg
  have c2 : Continuous (fun x => (v x)^2) := cv.pow 2
  have cc : Continuous (fun x => 2*d*v x) := continuous_const.mul cv
  have cs : Continuous (fun x => (v x)^2-2*d*v x) := c2.sub cc
  obtain ⟨y,hy,ey⟩ := pw.exists_mem_Ico₀ period_pos x
  have dv (a b : ℝ) : (∫ z in a..b, v z) = W b - W a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => dw z) (cv.intervalIntegrable ..)
  have seg {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
      2*t*(W b-W a) ≤ (∫ z in a..b, (v z)^2) + (b-a)*t^2 := by
    rw [← dv, ← intervalIntegral.integral_const_mul,
      ← smul_eq_mul (b-a), ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_add (c2.intervalIntegrable ..) intervalIntegrable_const]
    apply intervalIntegral.integral_mono_on hab
      ((continuous_const.mul cv).intervalIntegrable ..)
      ((c2.add continuous_const).intervalIntegrable ..)
    intro z _
    change 2*t*v z ≤ v z^2 + t^2
    nlinarith only [sq_nonneg (v z-t)]
  have eng : (∫ z in (0:ℝ)..period, (v z)^2) + period*d^2 ≤ period*G^2 := by
    have eq : (fun z => (g z)^2) = fun z => (v z)^2 - 2*d*v z + d^2 := by
      funext z
      unfold v
      ring
    rw [eq,intervalIntegral.integral_add (cs.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_sub (c2.intervalIntegrable ..)
        (cc.intervalIntegrable ..),
      intervalIntegral.integral_const_mul,dv,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,show W period = W 0 from by simpa using pw 0] at budget
    linarith only [budget]
  let t := 2*(W x-W 0)/period
  have left := seg hy.1 t
  have right := seg hy.2.le (-t)
  rw [← ey] at left right
  rw [show W period = W 0 from by simpa using pw 0] at right
  have sum : (∫ z in (0:ℝ)..y, (v z)^2) + (∫ z in y..period, (v z)^2) =
      ∫ z in (0:ℝ)..period, (v z)^2 := intervalIntegral.integral_add_adjacent_intervals
      (c2.intervalIntegrable (0:ℝ) y) (c2.intervalIntegrable y period)
  have tm : period*t = 2*(W x-W 0) := by unfold t; field_simp [period_pos.ne']
  change d^2 + t^2 ≤ G^2
  apply le_of_mul_le_mul_left _ period_pos
  linarith only [left,right,eng,sum,congrArg (fun r : ℝ => r*t) tm]

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.drift_split
