import Migration.GridPower

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel

def Mesh (F : ℕ → AngularPiece) := ∀ i ≤ 453, (F i).S = width i

variable {F : ℕ → AngularPiece} (p : Mesh F) {i : ℕ}

include p in
theorem allowance (hi : i ≤ 453) : limit i ≤ quota (path F) K i := by
  have b {j : ℕ} (hj : j ≤ 453) : bill (path F) K j = cost j := by
    rw [fee_eq,←p j hj]
    rfl
  have c : ∑ j ∈ Finset.range (i+1), bill (path F) K j =
      ∑ j ∈ Finset.range (i+1), cost j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact b ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi)
  rw [quota,b hi,credit,c]
  exact (discount i).trans (mul_le_mul_of_nonneg_right (bounds hi).1 (by positivity))

theorem sup_to_size {P : AngularPiece} {e s : ℝ} (a : 0 < e)
    (test : ∀ x ∈ Icc 0 period, P.S*|P.defectAngle s x| ≤ e) :
    P.S * P.defectSize s ≤ e := by
  have z := P.size
  have c : Continuous (P.defectAngle s) :=
    P.defect_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have l (x : ℝ) (hx : x ∈ Icc 0 period) :
      P.defectAngle s x ^ 2 ≤ (e/P.S)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀ z).mpr (by rw [mul_comm];exact test x hx)) _
  have v := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    ((c.pow 2).intervalIntegrable ..) intervalIntegrable_const l
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at v
  rw [mul_comm,←le_div_iff₀ z]
  apply le_of_sq_le_sq _ (by positivity)
  rw [P.size_sq,average,div_le_iff₀ period_pos,mul_comm ((e/P.S)^2)]
  exact v

/-- A single dyadic bound on the rescaled defect everywhere suffices. -/
def UniformError (F : ℕ → AngularPiece) : Prop :=
  ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, ∀ x ∈ Icc 0 period,
    (F i).S * |(F i).defectAngle s x| ≤ limit i

include p in
theorem errors (e : UniformError F) : Errors F K := by
  have bound (j : ℕ) (hj : j ≤ 453) (s : ℝ) (hs : s ∈ Icc 0 (F j).S) :
      (F j).S*(F j).defectSize s ≤ quota (path F) K j :=
    (sup_to_size (by unfold limit; positivity) (e j hj s hs)).trans (allowance p hj)
  constructor
  · intro j hj
    let q := quota (path F) K j
    let P := F j
    have pos := P.size
    have l (s : ℝ) (hs : s ∈ Icc 0 P.S) : P.defectSize s ^ 2 ≤ (q/P.S)^2 := by
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_div_iff₀ pos).mpr
        (by rw [mul_comm];exact bound j hj s hs)) _
    have v := intervalIntegral.integral_mono_on (μ:=volume) pos.le
      ((P.size_cont.pow 2).intervalIntegrable ..) intervalIntegrable_const l
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at v
    exact (mul_le_mul_of_nonneg_left v pos.le).trans_eq (show P.S*(P.S*(q/P.S)^2)=q^2 by field_simp)
  · intro j hj s hs
    have t : 0 < limit j := by unfold limit; positivity
    linarith only [bound j hj s hs,t,allowance p hj]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.allowance
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.sup_to_size
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.errors
