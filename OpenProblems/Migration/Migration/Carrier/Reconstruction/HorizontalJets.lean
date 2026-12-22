import Migration.Carrier.Reconstruction.FourthVariation

/-! # The corrected horizontal lift only needs six spatial derivatives and three time traces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Reconstruction

section

open Modulation Modulation.Horizontal
namespace Fourth
variable {U B : ℝ → ℂ}

theorem take6 (d : ContDiff ℝ 6 U) : ContDiff ℝ 5 (deriv U) := lower d
theorem take5 (d : ContDiff ℝ 5 U) : ContDiff ℝ 4 (deriv U) := lower d

theorem drive_three (d : ContDiff ℝ 6 U) : ContDiff ℝ 3 (drive U) :=
  lower (take5 (take6 d))

theorem lift_four (d : ContDiff ℝ 6 U) : ContDiff ℝ 4 (liftU U) :=
  ((d.of_le (by norm_num)).add (((finite P_smooth 4).div_const _).mul
    ((take6 d).of_le (by norm_num)))).sub
    (((finite Q_smooth 4).div_const _).mul (take5 (take6 d)))

theorem row₀_d (d : ContDiff ℝ 3 B) (ε x : ℝ) :
    HasDerivAt (fun y => row₀ B y (ε*y)) (row₁ ε B x (ε*x)) x := by
  apply ((fast shape_smooth x).mul (slow_d (d.differentiable (by simp) _).hasDerivAt)).congr_deriv
  unfold row₁
  ring

theorem row₁_d (d : ContDiff ℝ 3 B) (ε x : ℝ) :
    HasDerivAt (fun y => row₁ ε B y (ε*y)) (row₂ ε B x (ε*x)) x := by
  apply (((fast (smooth_deriv shape_smooth) x).mul (slow_d (d.differentiable (by simp) _).hasDerivAt)).add
    (((fast shape_smooth x).const_mul (ε:ℂ)).mul (slow_d ((take3 d).differentiable (by simp) _).hasDerivAt))).congr_deriv
  unfold row₂
  ring

theorem row₂_d (d : ContDiff ℝ 3 B) (ε x : ℝ) :
    HasDerivAt (fun y => row₂ ε B y (ε*y)) (row₃ ε B x (ε*x)) x := by
  apply ((((fast (smooth_deriv (smooth_deriv shape_smooth)) x).mul (slow_d (d.differentiable (by simp) _).hasDerivAt)).add
    (((fast (smooth_deriv shape_smooth) x).const_mul (2*(ε:ℂ))).mul
      (slow_d ((take3 d).differentiable (by simp) _).hasDerivAt))).add (((fast shape_smooth x).const_mul ((ε:ℂ)^2)).mul
      (slow_d ((take2 (take3 d)).differentiable (by simp) _).hasDerivAt))).congr_deriv
  unfold row₃
  ring

end Fourth

end

/-! ## Four derivatives of the actual lifted displacement -/

section

open Modulation Modulation.Horizontal
namespace Fourth
variable {U B : ℝ → ℂ}

variable (d : ContDiff ℝ 6 U)
include d

theorem lift_deriv (x : ℝ) :
    HasDerivAt (liftU U)
      (((deriv U x + shape x*drive U x)/drift)*T x) x := by
  have a := (P_d x).div_const (drift:ℂ)
  have b := (Q_d x).div_const (drift:ℂ)
  apply ((((d.differentiable (by simp) x).hasDerivAt).add (a.mul (((take6 d).differentiable (by simp) x).hasDerivAt))).sub
    (b.mul (((take5 (take6 d)).differentiable (by simp) x).hasDerivAt))).congr_deriv
  rw [drive,div_mul_eq_mul_div _ _ (T x),add_mul,mul_right_comm (shape x) _ (T x),shape_T]
  have v := Complex.ofReal_ne_zero.mpr drift_pos.ne'
  field_simp
  ring

theorem lift_frame :
    frame (liftU U) = fun x => (deriv U x + shape x*drive U x)/drift := by
  apply frame_eq
  exact funext fun x => (lift_deriv d x).deriv

theorem lift_one :
    deriv (frame (liftU U)) =
      fun x => (deriv (deriv U) x + row₁ 1 (drive U) x x)/drift := by
  rw [lift_frame d]
  funext x
  have j := row₀_d (drive_three d) 1 x
  simp only [one_mul] at j
  exact (((((take6 d).differentiable (by simp) x).hasDerivAt).add j).div_const (drift:ℂ)).deriv

theorem lift_two :
    deriv (deriv (frame (liftU U))) =
      fun x => (drive U x + row₂ 1 (drive U) x x)/drift := by
  rw [lift_one d]
  funext x
  have j := row₁_d (drive_three d) 1 x
  simp only [one_mul] at j
  exact (((((take5 (take6 d)).differentiable (by simp) x).hasDerivAt).add j).div_const (drift:ℂ)).deriv

theorem lift_three :
    deriv (deriv (deriv (frame (liftU U)))) =
      fun x => (deriv (drive U) x + row₃ 1 (drive U) x x)/drift := by
  rw [lift_two d]
  funext x
  have j := row₂_d (drive_three d) 1 x
  simp only [one_mul] at j
  exact (((((drive_three d).differentiable (by simp) x).hasDerivAt).add j).div_const (drift:ℂ)).deriv

end Fourth

end

/-! ## Three pointwise time derivatives suffice for the lift -/

section

open Modulation
namespace Fourth
variable {U : ℝ → ℝ → ℂ} {τ x : ℝ}

structure TimePair (U : ℝ → ℝ → ℂ) (τ x : ℝ) : Prop where
  zero : DifferentiableAt ℝ (fun s => U s x) τ
  one : DifferentiableAt ℝ (fun s => da U s x) τ
  two : DifferentiableAt ℝ (fun s => da (da U) s x) τ

open Modulation.Horizontal

theorem lift_velocity (d : TimePair U τ x) :
    HasDerivAt (fun s => Horizontal.lift U s x)
      (dt U τ x + P x/drift * dt (da U) τ x - Q x/drift * dt (da (da U)) τ x) τ :=
  (d.zero.hasDerivAt.add (d.one.hasDerivAt.const_mul _)).sub (d.two.hasDerivAt.const_mul _)

theorem lift_fields (h : ContDiff ℝ 6 (U τ)) (d : TimePair U τ x) :
    fields (Horizontal.lift U) τ x = low (da U τ x) (da (da U) τ x) (dt U τ x) +
      high x (extra U τ x) := by
  have e : dt (Horizontal.lift U) τ x = _ := (lift_velocity d).deriv
  simp only [fields,e]
  unfold Horizontal.lift
  rw [lift_three h,lift_two h,lift_one h,lift_frame h]
  simp [low,secondTime,Scale.column,high,extra,row₁,row₂,row₃,drive,da,add_div,add_sub_assoc]

end Fourth

end

end Reconstruction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.lift_four
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.row₂_d
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.lift_three
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.lift_velocity
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.lift_fields
