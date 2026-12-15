import Migration.SeedFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private theorem step {U W : ℝ → ℝ} (d : ∀ t, HasDerivAt U (W t) t)
    (b : ∀ t ∈ Icc 0 period, 0 ≤ W t) : MonotoneOn U (Icc 0 period) := by
  have cd : Continuous U := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) cd.continuousOn
  · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro t ht
  rw [(d t).deriv]
  exact b _ (Ioo_subset_Icc_self ht)

/-- Each point can be reached in either direction. Their two costs
sum to the full integral even for nonuniform error densities. -/
theorem oscillation {U V M : ℝ → ℝ} (p : Function.Periodic U period)
    (d : ∀ t, HasDerivAt U (V t) t) (c : Continuous M)
    (b : ∀ t ∈ Icc 0 period, |V t| ≤ M t) (x : ℝ) :
    2*(U x-U 0) ≤ ∫ t in (0:ℝ)..period, M t := by
  let F := fun y => ∫ t in (0:ℝ)..y, M t
  have diff (y : ℝ) : HasDerivAt F (M y) y :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 y)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have u := step (fun y => (diff y).sub (d y))
    (fun y hy => sub_nonneg.mpr (le_trans (le_abs_self _) (b y hy)))
  have v := step (fun y => (diff y).add (d y))
    (fun y hy => by linarith only [(abs_le.mp (b y hy)).1])
  obtain ⟨y,hy,eq⟩ := p.exists_mem_Ico₀ period_pos x
  have mem := Ico_subset_Icc_self hy
  have left := u (left_mem_Icc.mpr period_pos.le) mem hy.1
  have right := v mem (right_mem_Icc.mpr period_pos.le) hy.2.le
  have z : F 0 = 0 := by simp [F]
  have e : U period = U 0 := by simpa only [zero_add] using p 0
  simp only [Pi.sub_apply,Pi.add_apply,z,e] at left right
  rw [eq]
  change 2*(U y-U 0) ≤ F period
  linarith only [left,right]

theorem rms_oscillation {U V E : ℝ → ℝ} (p : Function.Periodic U period)
    (d : ∀ t, HasDerivAt U (V t) t) (c : Continuous E)
    (b : ∀ t ∈ Icc 0 period, |V t| ≤ |E t| + 1/10000)
    (m : (∫ t in (0:ℝ)..period, E t ^ 2) ≤ period * (1/800)^2)
    (x : ℝ) : U x-U 0 ≤ 189/40000 := by
  let M := fun t => 400*E t^2+(1/1600+1/10000)
  have cm : Continuous M := (continuous_const.mul (c.pow 2)).add continuous_const
  have eq (t : ℝ) (ht : t ∈ Icc 0 period) : |V t| ≤ M t := by
    have s := sq_nonneg (|E t|-1/800)
    rw [sub_sq,sq_abs] at s
    unfold M
    linarith only [s,b t ht]
  have w := oscillation p d cm eq x
  have k : Continuous fun t => 400*E t^2 := continuous_const.mul (c.pow 2)
  unfold M at w
  rw [intervalIntegral.integral_add (k.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at w
  have pp : period ≤ 7 := by unfold period;linarith only [Real.pi_lt_d4]
  linarith only [w,m,pp]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.oscillation
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.rms_oscillation
