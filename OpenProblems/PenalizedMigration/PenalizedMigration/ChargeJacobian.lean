import PenalizedMigration.ChargeLocal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ}

private def resc (a : ℝ) : State h ≃L[ℝ] State h where
  toFun := scale a
  invFun := scale (-a)
  left_inv := scale_cancel a
  right_inv := cancel_scale a
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (scale a).continuous
  continuous_invFun := (scale (-a)).continuous

def residual (hh : 0 < h) (F : State h → State h) (z : State h) := z - integrate hh (F z)

variable {F : State h → State h}

theorem Instant.bound (loc : Instant F) (hh : 0<h) {x : State h}
    (d : DifferentiableAt ℝ F x) {c : ℝ} (hc : 1≤c)
    (hd : 4*‖fderiv ℝ F x‖ ≤ c) (v : State h) :
    ‖scale (-(c^2)) (integrate hh (fderiv ℝ F x v))‖ ≤
      (1/2)*‖scale (-(c^2)) v‖ := by
  let y := scale (-(c^2)) v
  have eq : scale (c^2) (fderiv ℝ F x y) = fderiv ℝ F x v := by
    rw [←loc.linear x y d,show scale (c^2) y=v from cancel_scale _ _]
  rw [←eq]
  have hp : 0<c := zero_lt_one.trans_le hc
  apply (integrate_gain hh hc _).trans
  apply (mul_le_mul_of_nonneg_left ((fderiv ℝ F x).le_opNorm y) (by positivity : 0≤2/c)).trans
  rw [←mul_assoc,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (div_le_iff₀ hp).mpr (by linarith only [hd])

/-- Invertibility for arbitrary finite duration, without any smallness
assumption on the trajectory or its accumulated linearization. -/
theorem Instant.jacobian (loc : Instant F) (hh : 0<h) (x : State h)
    (d : DifferentiableAt ℝ F x) :
    ∃ e : State h ≃L[ℝ] State h, HasFDerivAt (residual hh F) (e : State h →L[ℝ] State h) x := by
  let c := 1+4*‖fderiv ℝ F x‖
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hd : 4*‖fderiv ℝ F x‖ ≤ c := le_add_of_nonneg_left zero_le_one
  let L := (integrate hh).comp (fderiv ℝ F x)
  let J := (scale (-(c^2))).comp (L.comp (scale (c^2)))
  have small : ‖J‖ < 1 := by
    refine lt_of_le_of_lt (J.opNorm_le_bound (by norm_num : (0:ℝ) ≤ 1/2) ?_) (by norm_num)
    intro z
    have b := loc.bound hh d hc hd (scale (c^2) z)
    rw [scale_cancel] at b
    exact b
  let W : State h ≃L[ℝ] State h := ContinuousLinearEquiv.ofUnit (Units.oneSub J small)
  let e := (resc (-(c^2))).trans (W.trans (resc (c^2)))
  refine ⟨e,?_⟩
  apply ((hasFDerivAt_id x).sub ((integrate hh).hasFDerivAt.comp x d.hasFDerivAt)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change v - L v = scale (c^2) (scale (-(c^2)) v - scale (-(c^2)) (L (scale (c^2) (scale (-(c^2)) v))))
  rw [map_sub,cancel_scale,cancel_scale]

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.Instant.jacobian
