import Migration.CubicPaid

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate ProjectedAngle Square
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Shifting the open end to the origin lets us use the angular identities
everywhere on the given path. Only the angle at the supplied endpoint is
known to be nonconstant. -/
theorem shifted_piece {f : ℝ → ℝ → ℝ} (sf : ContDiff ℝ ∞ (Function.uncurry f))
    (pf : ∀ t, Function.Periodic (f t) period) {S : ℝ} (last : ‖centreDir f S‖ < 1) :
    ∃ p : AngularPiece, ∀ t, p.f t = f (t+S) := by
  have c : Continuous (fun t => ‖centreDir f (t+S)‖) :=
    ((projected_primitive (ρ:=fun _ => 1) (b:=fun _ => 0) sf
      contDiff_const contDiff_const pf).1.continuous.comp
      (continuous_id'.add continuous_const)).norm
  have ev : {t : ℝ | ‖centreDir f (t+S)‖ < 1} ∈ 𝓝 0 :=
    c.continuousAt (isOpen_Iio.mem_nhds (by simpa using last :
      ‖centreDir f ((0:ℝ)+S)‖ < 1))
  obtain ⟨d,dp,sub⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨⟨d/2,fun t => f (t+S),half_pos dp,?_,fun t => pf _,?_⟩,fun _ => rfl⟩
  · exact sf.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  · intro t ht
    apply nc_of_centre
    apply sub
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self dp)

theorem mean_at_most_one (f : ℝ → ℝ → ℝ) (s : ℝ) : ‖centreDir f s‖ ≤ 1 := by
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=period)
    (f:=fun x => direction (f s x)) (C:=1) (fun x _ => (unit_direction _).le)
  have e := centre_avg f s
  rw [← e] at b
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos period_pos,sub_zero,
    abs_of_pos period_pos] at b
  apply le_of_mul_le_mul_left _ period_pos
  linarith only [b]

theorem shift_deriv {f : ℝ → ℝ → ℝ} (sf : ContDiff ℝ ∞ (Function.uncurry f))
    {p : AngularPiece} {S : ℝ} (shift : ∀ t, p.f t = f (t+S)) (s x : ℝ) :
    deriv (fun t => p.f t x) (s-S) = deriv (fun t => f t x) s := by
  have c : ContDiff ℝ ∞ (fun t => f t x) := sf.comp (contDiff_id.prodMk contDiff_const)
  have h := (c.differentiable (by simp) ((s-S)+S)).hasDerivAt
  have d := h.comp (s-S) ((hasDerivAt_id' (s-S)).add_const S)
  simp only [Function.comp_def,mul_one,sub_add_cancel] at d
  simp_rw [shift]
  exact d.deriv

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.shifted_piece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.mean_at_most_one
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.shift_deriv
