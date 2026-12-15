import Migration.CubicMass

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate ProjectedAngle Square
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Twin

theorem cubic_peak (p : AngularPiece) (b : Account) {i : ℕ} (d : Datum) (s : ℝ)
    (upper : p.radius d s ≤ (row i).E.cap) (cap : ‖centreDir p.f s‖ ≤ b.G)
    (peak : p.S * p.defectSize s ≤ 195*b.A)
    {r : ℝ} (rp : 0 < r) (t : Panel.Template r (p.f s))
    (g : 0 ≤ b.G) (small : b.G ≤ 1/100)
    (fee : (row i).E.cap^3*(1+b.G)*(b.A+p.S*(b.G*(185*r^3)))^2 ≤
      (5/4)^2*Panel.load (453-i)^2) :
    p.S^2 * (p.radius d s^3 * p.localMass s) ≤
      period * (195 * (5/4) * Panel.load (453-i))^2 := by
  have h := p.cubic_mass s small cap rp t
  have cor : 0 ≤ b.G*(185*r^3) := by positivity
  have pe := period_pos
  have sz := p.size
  have rd := p.radius_pos d s
  have cp := rd.trans_le upper
  have dn : 0 ≤ p.defectSize s := Real.sqrt_nonneg _
  have scale : p.S * (p.defectSize s + (b.G*(185*r^3))) ≤ 195 * (b.A + p.S*(b.G*(185*r^3))) := by
    linarith only [peak, mul_nonneg sz.le cor]
  calc
    _ ≤ p.S^2 * ((row i).E.cap^3 * ((1+b.G) * (period * (p.defectSize s + (b.G*(185*r^3)))^2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ rd.le upper 3) h (p.mass_nonneg s) (by positivity))
        (sq_nonneg _)
    _ = period * ((row i).E.cap^3 * (1+b.G)) * (p.S * (p.defectSize s + (b.G*(185*r^3))))^2 := by
      ring
    _ ≤ period * ((row i).E.cap^3 * (1+b.G)) * (195 * (b.A + p.S*(b.G*(185*r^3))))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scale 2) (by positivity)
    _ = period * 195^2 * ((row i).E.cap^3 * (1+b.G) * (b.A+p.S*(b.G*(185*r^3)))^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left fee (by positivity : 0 ≤ period * 195^2)).trans_eq
      (by ring)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.cubic_peak
