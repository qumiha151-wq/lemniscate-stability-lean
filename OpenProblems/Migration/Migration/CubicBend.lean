import Migration.CubicMultiplier
import Migration.CubicJensen

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate ProjectedAngle Square
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem bending_from_stress {f : ℝ → ℝ} {r R g : ℝ} (t : Panel.Template r f)
    (rp : 0 < r) (ru : r ≤ 263) (rate : -(2000000000:ℝ) ≤ logRate f)
    (lo : 15/2 ≤ R) (hi : g ≤ 1/100) :
    jetEn 1 f ≤ 400^2 * (R * (1-g)^3) := by
  have cj := continuous_iff_continuousAt.mpr (fun x => (diff_jet t.smooth 3 x).continuousAt)
  have av := slope_average (diff_jet t.smooth 1) (diff_jet t.smooth 2) cj
    (periodic_jet t.per 1) (periodic_jet t.per 2) (m:=132000) (B:=27500000000)
    (by norm_num) (by norm_num) (fun x => (template_bounds t rp ru x).1)
    (fun x => (template_bounds t rp ru x).2)
  have est := energy_by_stress (A:=180000) (L:=2000000000) t.smooth rate av
  have per : period ≤ 63/10 := by unfold period; linarith only [Real.pi_lt_d2]
  have low : (99:ℝ)/100 ≤ 1-g := by linarith
  have val := mul_le_mul lo (pow_le_pow_left₀ (by norm_num) low 3)
    (by norm_num) (by linarith : 0 ≤ R)
  linarith only [est,per,val]

open Twin

def IncrementBound (z : Cubic) (S : ℝ) : Prop :=
  3*((z.b:ℝ)-z.a)/10^12 + 1/50000 ≤ 2000000000*S ∧
  3*((z.c:ℝ)-z.b)/10^12 + 1/50000 ≤ 2000000000*S ∧
  3*((z.d:ℝ)-z.c)/10^12 + 1/50000 ≤ 2000000000*S

theorem IncrementBound.speed {z : Cubic} {S x : ℝ} (cap : IncrementBound z S)
    (hx : x ∈ Icc 0 1) :
    z.slope x + 1/50000 ≤ 2000000000*S := by
  have h := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  unfold Cubic.slope
  linarith only [mul_le_mul_of_nonneg_right cap.1 (sq_nonneg (1-x)),
    mul_le_mul_of_nonneg_right cap.2.1 h,mul_le_mul_of_nonneg_right cap.2.2 (sq_nonneg x)]

theorem Pass.rate_floor {p : AngularPiece} {z : Twin} (h : p.Pass z)
    (cap : IncrementBound z.E p.S) {s : ℝ} (hs : s ∈ Icc 0 p.S) :
    -(2000000000:ℝ) ≤ logRate (p.f s) := by
  have x : 1-s/p.S ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one p.size).mpr hs.2),
      sub_le_self _ (div_nonneg hs.1 p.size.le)⟩
  apply le_of_mul_le_mul_left _ p.size
  linarith only [cap.speed x,(abs_le.mp (h.energy s hs)).1]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.bending_from_stress
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.IncrementBound.speed
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Pass.rate_floor
