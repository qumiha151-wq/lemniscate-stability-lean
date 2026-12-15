import Migration.DirectLandau
import Migration.DirectUniform

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open ModelField
variable {k : ℝ} {f : ℝ → ℝ}

structure BoxBound (k : ℝ) (f : ℝ → ℝ) : Prop where
  first : ∀ x, |rootJet k f 1 x| ≤ 1
  third : ∀ x, |rootJet k f 3 x| ≤ 27/40

namespace BoxBound
variable (h : BoxBound k f) (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period)
  (kp : 0 < k)
include h sm per kp

theorem slope_sq (x : ℝ) :
    rootJet k f 2 x ^ 2 ≤ 27/20*(1-|rootJet k f 1 x|) := by
  let u := fromAngle sm per kp 1
  let t := fromAngle sm per kp 2
  have p : 0 < (27:ℝ)/40 := by norm_num
  have d (y : ℝ) : HasDerivAt u.val (k*t.val y) y := u.rate y
  have e (y : ℝ) : HasDerivAt t.val (k*t.grad y) y := t.rate y
  change t.val x ^ 2 ≤ 27/20*(1-|u.val x|)
  rcases le_total 0 (u.val x) with lo|hi
  · rw [abs_of_nonneg lo]
    have q := landau_upper kp p d e (U:=1) (fun y => (abs_le.mp (h.first y)).2)
      (fun y => (abs_le.mp (h.third y)).1) x
    linarith only [q]
  · rw [abs_of_nonpos hi]
    have q := landau_upper kp p (u:= -u.val) (t:= -t.val) (j:= -t.grad)
      (fun y => (d y).neg.congr_deriv (by rw [Pi.neg_apply,mul_neg]))
      (fun y => (e y).neg.congr_deriv (by rw [Pi.neg_apply,mul_neg]))
      (U:=1) (fun y => by
        have low : -1 ≤ u.val y := (abs_le.mp (h.first y)).1
        rw [Pi.neg_apply]
        linarith only [low])
      (fun y => neg_le_neg (abs_le.mp (h.third y)).2) x
    simp only [Pi.neg_apply,neg_sq] at q
    linarith only [q]

theorem second (x : ℝ) : |rootJet k f 2 x| ≤ 6/5 := by
  have a : rootJet k f 2 x ^ 2 ≤ 27/20 :=
    (h.slope_sq sm per kp x).trans (by linarith only [abs_nonneg (rootJet k f 1 x)])
  rw [←sq_abs] at a
  nlinarith only [a]

theorem pointwise : Pointwise k f :=
  ⟨fun x => (h.first x).trans (by norm_num),
   fun x => (h.second sm per kp x).trans (by norm_num),
   fun x => (h.third x).trans (by norm_num),
   fun x => box_potential (h.first x) (h.third x)⟩

end BoxBound

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.BoxBound.slope_sq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.BoxBound.second
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.BoxBound.pointwise
