import Migration.Carrier.ExtremalEquation

/-! # Every negative periodic eigenfield is smooth and centered -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable {V W : Jet} {s t : ℝ}

structure Negative (V : Jet) (s : ℝ) : Prop where
  neg : s < 0
  per : Function.Periodic V.v (2*π)
  nz : V.v ≠ 0
  eqn : ∀ r, V.J r = s * V.v r

theorem eigen_moment {g : ℝ → ℝ} (e : ∀ r, V.J r = s * V.v r) :
    moment g V.J = s * moment g V.v := by
  rw [funext e]
  unfold moment
  simp only [mul_left_comm (g _) s]
  exact prim_scale _ _ _

namespace Negative

theorem centered (h : V.Negative s) : V.Centered := by
  obtain ⟨a,b⟩ := V.balanced h.per
  rw [eigen_moment h.eqn] at a b
  exact ⟨h.per,(mul_eq_zero.mp a).resolve_left h.neg.ne,(mul_eq_zero.mp b).resolve_left h.neg.ne⟩

theorem energy (h : V.Negative s) : V.energy < 0 := by
  change moment V.v V.J < 0
  rw [eigen_moment h.eqn]
  exact mul_neg_of_neg_of_pos h.neg (mass_pos V.cv h.per h.nz)

theorem jump (h : V.Negative s) : V.jump ≠ 0 := V.negative_jump h.per h.energy

theorem smooth (h : V.Negative s) : ContDiff ℝ ∞ V.v := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using V.cv
  | succ n ih =>
    have d : ContDiff ℝ n V.J := by
      rw [funext h.eqn]
      exact contDiff_const.mul ih
    exact (V.gain d).of_le (by gcongr; omega)

theorem mix_eqn (h : V.Negative s) (j : W.Negative s) (a b r : ℝ) :
    (V.mix W a b).J r = s * (V.mix W a b).v r := by
  rw [mix_J,h.eqn,j.eqn]
  simp only [mix]
  ring

end Negative
end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.Negative.smooth
#print axioms MigrationGeometry.Carrier.Jet.Negative.centered
#print axioms MigrationGeometry.Carrier.Jet.Negative.jump
