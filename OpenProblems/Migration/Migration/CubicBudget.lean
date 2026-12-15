import Migration.CubicMass

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate ProjectedAngle Square
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Twin

variable {p : AngularPiece} {b : Account} {i : ℕ} {r : ℝ}

/-- A cubic allowance for the velocity mismatch before integrating.
Only the angular residual and bounds on the reference are inputs. -/
def cubicPayment (b : Account) (S r : ℝ) (i : ℕ) :=
  (row i).E.cap^3 * (1+b.G) * (b.A+S*(b.G*(185*r^3)))^2

theorem cubic_source {i : ℕ} (p : AngularPiece) (b : Account)
    (rms : p.S * (∫ s in (0:ℝ)..p.S, p.defectSize s ^ 2) ≤ b.A^2)
    (pos : 0 < b.A) (bg : 0 ≤ b.G) (small : b.G ≤ 1/100)
    (cap : ∀ s ∈ Icc 0 p.S, ‖centreDir p.f s‖ ≤ b.G)
    (rp : 0 < r) (test : ∀ s ∈ Icc 0 p.S, Panel.Template r (p.f s)) :
    p.S * ((row i).E.cap ^ 3 * ∫ s in (0:ℝ)..p.S, p.localMass s) ≤
      period * cubicPayment b p.S r i := by
  have nn : 0 ≤ b.G * (185*r^3) := by positivity
  have ca : Continuous (fun s => (1+b.G) * (period * (p.defectSize s + (b.G*(185*r^3)))^2)) :=
    continuous_const.mul (continuous_const.mul ((p.size_cont.add continuous_const).pow 2))
  have k := intervalIntegral.integral_mono_on (μ:=volume) p.size.le
    (p.mass_continuous.intervalIntegrable_of_Icc p.size.le) (ca.intervalIntegrable 0 p.S)
    (fun s hs => p.cubic_mass s small (cap s hs) rp (test s hs))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at k
  have j := (rms_shift p.size_cont p.size pos nn rms).2
  have rc : 0 ≤ (row i).E.cap := by unfold Cubic.cap; positivity
  have per := period_pos
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (pow_nonneg rc 3)) p.size.le).trans
  calc
    _ = period * ((row i).E.cap^3 * (1+b.G)) *
        (p.S * ∫ s in (0:ℝ)..p.S, (p.defectSize s + (b.G*(185*r^3)))^2) := by ring
    _ ≤ period * ((row i).E.cap^3 * (1+b.G)) *
        (b.A+p.S*(b.G*(185*r^3)))^2 := mul_le_mul_of_nonneg_left j (by positivity)
    _ = period * ((row i).E.cap^3 * (1+b.G) * (b.A+p.S*(b.G*(185*r^3)))^2) := by ring
    _ = _ := rfl

variable {F : ℕ → AngularPiece}

theorem AllPass.sharp_source (h : AllPass F) {j : ℕ} (hj : j ≤ 453)
    (src : (F j).S * ((row j).E.cap ^ 3 * ∫ s in (0:ℝ)..(F j).S, (F j).localMass s) ≤
      period * cubicPayment b (F j).S r j) :
    (panels F 453 j).integralMass ≤ period * cubicPayment b (F j).S r j := by
  let p := F j
  let d := right F 453 j
  have ident (s : ℝ) : (panels F 453 j).loadMass s = p.radius d s ^ 3 * p.localMass s :=
    p.mass_identity d _ _ s
  apply le_trans _ src
  rw [Panel.integralMass]
  simp_rw [ident]
  apply mul_le_mul_of_nonneg_left _ p.size.le
  rw [← intervalIntegral.integral_const_mul]
  have c : ContinuousOn (fun s => p.radius d s ^ 3 * p.localMass s) (Icc 0 p.S) :=
    ((p.smooth_radius d).continuous.pow 3).continuousOn.mul p.mass_continuous
  have v : ContinuousOn (fun s => (row j).E.cap ^ 3 * p.localMass s) (Icc 0 p.S) :=
    continuousOn_const.mul p.mass_continuous
  apply intervalIntegral.integral_mono_on p.size.le (c.intervalIntegrable_of_Icc p.size.le)
    (v.intervalIntegrable_of_Icc p.size.le)
  intro s hs
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (p.radius_pos d s).le (h.upper hj hs) 3)
    (p.mass_nonneg s)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.cubic_source
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.AllPass.sharp_source
