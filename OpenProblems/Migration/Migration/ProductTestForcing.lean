import Migration.ProductTestShift

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Piece
variable {n m : ℕ} (u : Piece n m)

def V (s : ℝ) := -(u.q 3 s 0+u.q 1 s 0^3/2)*(turns (u.ang s 0)).im -
    (u.P s 0 - u.q 1 s 0*u.q 2 s 0)*(turns (u.ang s 0)).re

namespace Shift
variable {u} {c δ s : ℝ} (b : u.Shift c δ) (hs : s ∈ Icc 0 1)
include b hs

theorem transport (x : ℝ) :
    |(iteratedDeriv 1 (u.F c s) x-u.q 1 s x)*u.drift s x| ≤ δ*2^36 := by
  rcases b.bounds with h|h
  · rw [equal (s:=s) (u:=u) h (by decide : 0<1) x,sub_self,zero_mul,abs_zero]
    exact mul_nonneg b.dn (by norm_num)
  rw [abs_mul]
  exact mul_le_mul (b.diff hs (by decide) x) (h s hs x).2.2 (abs_nonneg _) b.dn

theorem forcing (x : ℝ) : |deriv (fun y => u.F c y x) s +
    u.S*trialRate (u.F c s) (u.B s) (u.P s) x - u.rateError s x| ≤
    (1+u.S*(1+2^36))*δ := by
  rw [(u.time c s x).deriv]
  have a : |c*Real.sin x| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one x)).trans b.close
  have g : |(iteratedDeriv 1 (u.F c s) x-u.q 1 s x)*u.drift s x -
      (iteratedDeriv 4 (u.F c s) x - u.q 4 s x)| ≤ δ*2^36 + δ :=
    (abs_sub ..).trans (add_le_add (b.transport hs x) (b.diff hs (by decide) x))
  rw [show deriv (fun y => u.ang y x) s - c*Real.sin x +
    u.S*trialRate (u.F c s) (u.B s) (u.P s) x - u.rateError s x =
    u.S*((iteratedDeriv 1 (u.F c s) x-u.q 1 s x)*u.drift s x -
      (iteratedDeriv 4 (u.F c s) x - u.q 4 s x)) - c*Real.sin x by
    unfold trialRate rateError drift; ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg u.sn]
  linarith only [mul_le_mul_of_nonneg_left g u.sn,a]

theorem lift (a : |u.ang s 0| ≤ 3) :
    |sampled (u.F c s) (u.P s) - u.V s| ≤ 2^28*δ := by
  obtain ⟨r,t⟩ := turns_bound a
  have ri : |(turns (u.ang s 0)).im| ≤ 2 := by
    have z := Real.abs_sin_le_one (u.ang s 0)
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp t).2,(abs_le.mp z).1],
      by linarith only [(abs_le.mp t).1,(abs_le.mp z).2]⟩
  have rr : |(turns (u.ang s 0)).re| ≤ 2 := by
    have z := Real.abs_cos_le_one (u.ang s 0)
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp r).2,(abs_le.mp z).1],
      by linarith only [(abs_le.mp r).1,(abs_le.mp z).2]⟩
  have k : |(iteratedDeriv 3 (u.F c s) 0-u.q 3 s 0) +
      (iteratedDeriv 1 (u.F c s) 0^3-u.q 1 s 0^3)/2| ≤ 2^20*δ := by
    apply (abs_add_le ..).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [b.diff hs (by decide : 0<3) 0,b.cube hs 0,b.dn]
  rw [show sampled (u.F c s) (u.P s) - u.V s =
    (iteratedDeriv 1 (u.F c s) 0*iteratedDeriv 2 (u.F c s) 0-u.q 1 s 0*u.q 2 s 0)*
      (turns (u.ang s 0)).re -
    ((iteratedDeriv 3 (u.F c s) 0-u.q 3 s 0) +
      (iteratedDeriv 1 (u.F c s) 0^3-u.q 1 s 0^3)/2)*(turns (u.ang s 0)).im by
      simp only [sampled,normalRate,V,at_zero]
      ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul]
  have l := mul_le_mul (b.cross hs 0) rr (abs_nonneg _) (mul_nonneg (by norm_num) b.dn)
  have j := mul_le_mul k ri (abs_nonneg _) (mul_nonneg (by norm_num) b.dn)
  linarith only [l,j,b.dn]

end Shift
end Piece

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Shift.forcing
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Shift.lift
