import Migration.DiscountData

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel
namespace Reference
variable {F : ℕ → AngularPiece} {k : ℕ → ℝ} {a : ℝ}
  (h : Reference F k a)  {i : ℕ} {s : ℝ}
include h

omit h in
private theorem offset_le {i j : ℕ} (ij : i ≤ j) :
    offset F 453 Seed.anchor i ≤ offset F 453 Seed.anchor j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ij)
    (fun l _ _ => ((F l).elapsed_pos _ (F l).size).le)

theorem skip {j : ℕ} (hj : j ≤ 453) (hs : s ∈ Icc 0 (F i).S)
    {v : ℝ} (hv : v ∈ Icc 0 (F j).S) (gap : i+2 ≤ j) :
    3000*(F (i+1)).S ≤ (path F j).t v - (path F i).t s := by
  have m (l : ℕ) : MonotoneOn (path F l).t (Icc 0 (F l).S) :=
    ((path F l).monotone (clocks F 453 Seed.anchor l)).monotoneOn
  have l := m i hs (path F i).final_mem hs.2
  rw [(h.joined i (by omega)).time] at l
  have u := m j (path F j).start hv hv.1
  have sec : 3000*(F (i+1)).S ≤ span F 453 Seed.anchor (i+1) := by
    let p := F (i+1)
    let d := input F (i+1)
    have b (a : ℝ) (ha : a ∈ Icc 0 p.S) : 3000 ≤ p.radius d a ^ 4 :=
      le_trans (by norm_num : (3000:ℝ) ≤ (15/2)^4)
        (pow_le_pow_left₀ (by norm_num) (h.radius (i+1) (by omega) a ha).1 _)
    have c := intervalIntegral.integral_mono_on (μ:=volume) p.size.le intervalIntegrable_const
      (((p.smooth_radius d).continuous.pow 4).intervalIntegrable ..) b
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at c
    exact c
  have mid := offset_le (F:=F) gap
  rw [offset,Finset.sum_range_succ (n:=i+1)] at mid
  rw [path,begins] at l u
  change offset F 453 Seed.anchor (i+1)+span F 453 Seed.anchor (i+1) ≤ _ at mid
  linarith only [l,u,mid,sec]

theorem spacing (hi : i < 453) :
    16^4 * HeatBudget.span (k i) < 3000*(F (i+1)).S := by
  have kp := h.kp i hi.le
  have d := (h.ratio i hi).2
  have m := (h.mesh (i+1) hi).1
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (by norm_num) (h.kp (i+1) hi).le) d 4) (F (i+1)).size.le
  unfold HeatBudget.span
  rw [div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [m,u]

end Reference

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.skip
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.spacing
