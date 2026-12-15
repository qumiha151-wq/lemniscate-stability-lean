import Migration.HalfWide

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s T R : ℝ}

theorem View.gradient {D : Panel} {f : ℝ → ℝ} (v : View D a T R f)
    (sf : ContDiff ℝ ∞ f) (x : ℝ) :
    curvatureGradient (D.atCountdown a T) x = iteratedDeriv 2 f x / R^2 := by
  rw [curvatureGradient,arcDerivative,v.speed_eq,funext v.first,
    ((diff_jet sf 1 x).div_const R).deriv,smul_eq_mul]
  ring

structure Profile (Y : ℝ → ℂ) (K R : ℝ) : Prop where
  size : 7 ≤ R
  speed_eq : ∀ x, speed Y x = R
  bend : ∀ x, |R/K * curvature Y x| ≤ 2
  grad : ∀ x, |(R/K)^2 * curvatureGradient Y x| ≤ 2

theorem Plan.profile_at (p : Plan P k) (d : Wide P k u)
    (hi : i ≤ j) (hj : j ≤ 453) (hs : s ∈ Icc 0 (P i).S)
    (ha : a ∈ Icc 0 (P j).S) (safe : Safe P j a)
    (weak : AllSlices P (Enclosure P k u) j a)
    (age : (P i).t s < (P j).t a) :
    ∃ R, Profile ((P j).orbit a ((P j).t a - (P i).t s)) (k i) R := by
  obtain ⟨H,b,θ,h⟩ := native_history age.le
  have hb : b ∈ Icc (0:ℝ) b := ⟨h.end_mem.1,le_rfl⟩
  have kp : 0 < k i := zero_lt_one.trans_le (d.scales.roots i (hi.trans hj)).1
  have co := h.coefficients p d hi hj hs ha safe weak hb (by rw [sub_self]; exact (span_pos kp).le)
  have z := h.view b hb
  rw [h.reach] at z
  let R := radiusFromPhase ((P j).run.r a) θ b
  have rp : 0 < R := z.pos
  have low := p.radius_floor hj ha safe (T:=(P i).t s) ⟨p.nonneg (hi.trans hj) hs,age.le⟩
  rw [z.measure] at low
  have same : (P j).orbit a ((P j).t a-(P i).t s) = (P j).atCountdown a ((P i).t s) := by
    rw [atCountdown,max_eq_left (sub_nonneg.mpr age.le)]
  rw [same]
  refine ⟨R,le_of_mul_le_mul_left low period_pos,z.speed_eq,?_,?_⟩
  · intro x
    rw [← z.factor (k i),z.curve,abs_div,abs_of_pos kp,div_le_iff₀ kp]
    exact co.v x
  · intro x
    rw [z.gradient (h.path.smooth b),div_pow,div_mul_div_comm,mul_comm,
      mul_div_mul_right _ _ (pow_pos rp 2).ne',abs_div,abs_of_pos (pow_pos kp 2),
      div_le_iff₀ (pow_pos kp 2)]
    exact co.w x

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.View.gradient
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.profile_at
