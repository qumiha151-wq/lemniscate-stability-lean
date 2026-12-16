import Migration.FlowTurnCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Turn
structure Code where
  h : ℝ
  v : ℝ
  positive : 0 < h
  bound : |v| * (Real.pi/2) ≤ h

namespace Profile
variable (p : Profile)
theorem all_pos (x : ℝ) : 0 < Turn.affine (p.offset 0) p.v x := by
  obtain ⟨z,rfl⟩ := p.covers x
  rw [Turn.affine,← p.affine]
  exact p.up z

theorem center : 0 < p.offset 0 := by simpa [Turn.affine] using p.all_pos 0

theorem range_bound : |p.v| * (Real.pi/2) ≤ p.offset 0 := by
  have u := (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1
  have b := (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1
  have high : 0 ≤ p.offset 0 + p.v*(Real.pi/2) :=
    ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul u))
      (Eventually.of_forall fun x => (p.all_pos x).le)
  have low : 0 ≤ p.offset 0 + p.v*(-(Real.pi/2)) :=
    ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul b))
      (Eventually.of_forall fun x => (p.all_pos x).le)
  rw [← abs_of_nonneg (show 0 ≤ Real.pi/2 by positivity),← abs_mul,abs_le]
  constructor <;> linarith
def code : Code := ⟨p.offset 0,p.v,p.center,p.range_bound⟩
end Profile

namespace Code
variable (u : Code) (x : ℝ)
def lower := u.h/(Real.pi/2)
def H := affine u.h u.v x

theorem lower_pos : 0 < u.lower := div_pos u.positive (by positivity)

theorem lower_H : u.lower / Real.sqrt (1+x^2) ≤ u.H x := by
  have b : |u.v| ≤ u.lower := (le_div_iff₀ (by positivity : 0 < Real.pi/2)).mpr u.bound
  have h := mul_le_mul_of_nonneg_right b (abs_nonneg (Real.arctan x))
  have a : |Real.arctan x| < Real.pi/2 := abs_lt.mpr
    ⟨Real.neg_pi_div_two_lt_arctan x,Real.arctan_lt_pi_div_two x⟩
  have t := Real.sin_le (sub_nonneg.mpr a.le)
  rw [Real.sin_pi_div_two_sub,Real.cos_abs,Real.cos_arctan] at t
  have e : u.lower * (Real.pi/2) = u.h := div_mul_cancel₀ _ (by positivity)
  rw [← abs_mul] at h
  unfold H affine
  have w := mul_le_mul_of_nonneg_left t u.lower_pos.le
  rw [← mul_div_assoc,mul_one] at w
  linarith only [w,e,h,neg_le_abs (u.v * Real.arctan x)]

theorem pos : 0 < u.H x := lt_of_lt_of_le (div_pos u.lower_pos (by positivity)) (u.lower_H x)

theorem density :
    u.lower^3 * (Real.sqrt (1+x^2))⁻¹ ≤ mass u.h u.v x := by
  have d : 0 < 1+x^2 := by positivity
  have k := u.lower_pos
  have r := pow_le_pow_left₀ (show 0 ≤ u.lower / Real.sqrt (1+x^2) by positivity) (u.lower_H x) 3
  apply le_trans _ (mul_le_mul_of_nonneg_right r d.le)
  apply le_of_eq
  field_simp
  ring_nf
  rw [Real.sq_sqrt d.le]

end Code

end Turn

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Turn.Profile.range_bound
#print axioms MigrationGeometry.Chart.Turn.Code.pos
#print axioms MigrationGeometry.Chart.Turn.Code.density
