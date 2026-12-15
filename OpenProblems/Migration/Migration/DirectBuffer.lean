import Migration.DirectDrift

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace MirrorCheck
variable {k : ℝ} {f : ℝ → ℝ}

private theorem rescale_down {z B C : ℝ} {n : ℕ}
    (kp : 0 < k) (u : |z/k^n| ≤ B) (c : B ≤ C*(9/10)^n) :
    |z/(9/10*k)^n| ≤ C := by
  have pp : 0 < 9/10*k := by positivity
  rw [abs_div,abs_of_pos (pow_pos kp n),div_le_iff₀ (pow_pos kp n)] at u
  rw [abs_div,abs_of_pos (pow_pos pp n),div_le_iff₀ (pow_pos pp n),mul_pow,←mul_assoc]
  exact u.trans (mul_le_mul_of_nonneg_right c (pow_pos kp _).le)

theorem buffered (h : MirrorCheck k f) (kp : 0 < k) :
    Panel.BufferedAngle (9/10*k) f := by
  refine ⟨⟨h.smooth,h.reflect.periodic,?_,?_,?_,?_⟩,?_⟩
  · exact fun x => rescale_down (n:=1) kp (h.first x) (by norm_num)
  · exact fun x => rescale_down (n:=2) kp
      (h.toBoxBound.second h.smooth h.reflect.periodic kp x) (by norm_num)
  · exact fun x => rescale_down (n:=3) kp (h.third x) (by norm_num)
  · exact fun x => rescale_down kp (h.drift kp x) (by norm_num)
  · exact fun x => rescale_down (n:=3) kp (h.third x) (by norm_num)

theorem template (h : MirrorCheck k f) (kp : 0 < k) :
    Panel.Template k f :=
  ((h.buffered kp).expand (by positivity) (by linarith only [kp])).toTemplate

end MirrorCheck

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.MirrorCheck.buffered
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.MirrorCheck.template
