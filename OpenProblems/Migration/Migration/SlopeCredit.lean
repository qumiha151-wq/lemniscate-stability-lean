import Migration.SlopeCost

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A bounded primitive across all launch intervals. It has an integrable
singularity at the observation time and no dependence on the partition. -/
def credit (r t : ℝ) : ℝ :=
  let y := r^2*eighth (t/16^4)^3
  y/(1+y)

def creditRate (r t v : ℝ) : ℝ :=
  let h := eighth (t/16^4)
  (3/8)*r^2*v / (16^4*h^5*(1+r^2*h^3)^2)

theorem credit_mem (r : ℝ) {t : ℝ} (ht : 0 ≤ t) : credit r t ∈ Icc 0 1 := by
  have nn : 0 ≤ eighth (t/16^4) := Real.rpow_nonneg (by positivity) _
  dsimp [credit]
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem credit_cont (r : ℝ) {t : ℝ} (ht : 0 ≤ t) : ContinuousAt (credit r) t := by
  have nn : 0 ≤ eighth (t/16^4) := Real.rpow_nonneg (by positivity) _
  have c : Continuous (fun v : ℝ => r^2*eighth (v/16^4)^3) :=
    continuous_const.mul ((eighth_cont.comp (continuous_id'.div_const _)).pow _)
  exact c.continuousAt.div (continuousAt_const.add c.continuousAt) (by dsimp; positivity)

theorem credit_rate (r : ℝ) {t : ℝ → ℝ} {a v : ℝ} (d : HasDerivAt t v a)
    (p : 0 < t a) : HasDerivAt (fun b => credit r (t b)) (creditRate r (t a) v) a := by
  have tp : 0 < t a/16^4 := by positivity
  have hp := eighth_pos tp
  have f : HasDerivAt (fun b => eighth (t b/16^4)) (v/(8*16^4*eighth (t a/16^4)^7)) a := by
    apply ((d.div_const (16^4)).rpow_const (p:=1/8) (Or.inl tp.ne')).congr_deriv
    rw [eighth,← Real.rpow_mul_natCast tp.le, show (1/8:ℝ) - 1 = -(1/8*(↑(7:ℕ):ℝ)) by norm_num,
      Real.rpow_neg tp.le]
    field_simp
  have y := (f.pow 3).const_mul (r^2)
  apply (y.div (y.const_add 1) (by dsimp; positivity)).congr_deriv
  dsimp [creditRate]
  field_simp
  ring

theorem credit_lower {r t v : ℝ} (rp : 0 < r) (ru : r ≤ 300) (tp : 0 < t)
    (short : t/16^4 ≤ span r) (lo : 3000 ≤ v) :
    r^2/(256*eighth (t/16^4)^5) ≤ creditRate r t v := by
  let h := eighth (t/16^4)
  have hp : 0 < h := eighth_pos (by positivity)
  have a := span_rate rp (by positivity) short
  have y : r^2*h^3 ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le_one
    have le := mul_le_mul (pow_le_pow_left₀ (by positivity) a 3) ru rp.le (by norm_num)
    change (r*h^2)^3*r ≤ _ at le
    linarith
  have b := pow_le_pow_left₀ (by positivity) (add_le_add_right y 1) 2
  change r^2/(256*h^5) ≤ (3/8)*r^2*v/(16^4*h^5*(1+r^2*h^3)^2)
  field_simp
  linarith

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.credit_mem
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.credit_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.credit_rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.credit_lower
