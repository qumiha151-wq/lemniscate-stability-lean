import Migration.PointRoute
import Migration.PointTaylor

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Two scalar polynomials can check the geometry once the angle has
been specified. In shifted coordinates q=f+π/2 the height expression
uses just polynomial operations and a centered stress primitive. -/
structure PointTest (F : ℕ → AngularPiece) (r z : ℕ → ℝ → ℝ) : Prop where
  start : 5652428/10^8 ≤ z 453 (F 453).S
  join : ∀ i < 453, z (i+1) 0 ≤ z i (F i).S
  diff : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, DifferentiableAt ℝ (z i) s
  phase : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, |(F i).f s 0 + Real.pi/2| ≤ 3
  rate : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, (F i).S * |deriv (z i) s +
    r i s * sampleRate ((F i).f s)| ≤ 7/10^7
  last : z 0 0 ≤ -(2811/1000)

namespace PointTest
variable {F : ℕ → AngularPiece} {r z : ℕ → ℝ → ℝ} {k : ℕ → ℝ} {a : ℝ}
    (u : PointTest F r z) (h : Travel F k a) (w : ScaleTest F r)
include u h w

theorem height : HeightTest F r z := by
  refine ⟨u.start,u.join,u.diff,?_,u.last⟩
  intro i hi s hs
  let f := (F i).f s
  let d := deriv (z i) s
  have l := (h.roots i hi).1
  have p : 0 < k i := by linarith only [l]
  have b : |r i s * (liftRate f - sampleRate f)| ≤ 15*(16*(k i)^3*(1/10^10)) := by
    rw [abs_mul,abs_of_pos (w.positive hi hs)]
    exact mul_le_mul ((w.band i hi s hs).2.trans (by norm_num))
      (sample_close (h.mirror i hi s hs) p (u.phase i hi s hs)) (abs_nonneg _) (by norm_num)
  have m : (F i).S*(16*(k i)^3) ≤ 1 := by
    have n := mul_pos (F i).size (pow_pos p 3)
    linarith only [mul_le_mul_of_nonneg_right l n.le,(h.mesh i hi).2,n]
  have v : (F i).S*|d+r i s*sampleRate f| ≤ 7/10^7 := u.rate i hi s hs
  change (F i).S * |d+r i s*liftRate f| ≤ _
  rw [show d+r i s*liftRate f =
    d+r i s*sampleRate f+r i s*(liftRate f-sampleRate f) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (F i).size.le).trans
  linarith only [v,mul_le_mul_of_nonneg_left b (F i).size.le,m]

theorem crossing (e : Errors F k) :
    ∃ T, 0 < T ∧ ∃ B A, Seed.Orbit a B A ∧
      (∀ x, 1/100 ≤ (B.position 0 x).im) ∧ ∀ x, (B.position T x).im < -(1/1000) :=
  h.crossing w (u.height h w) e

end PointTest

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.PointTest.height
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.PointTest.crossing
