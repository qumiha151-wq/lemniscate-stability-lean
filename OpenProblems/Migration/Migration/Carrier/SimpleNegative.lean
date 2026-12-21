import Migration.Carrier.NegativeEigenfield

/-! # The angular jump is a coordinate on the entire negative eigenspace -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable {V W : Jet} {s t : ℝ}

namespace Negative

theorem combination (h : V.Negative s) (j : W.Negative t) :
    (V.mix W W.jump (-V.jump)).jump = 0 ∧
    0 ≤ (V.mix W W.jump (-V.jump)).energy := by
  have u : (V.mix W W.jump (-V.jump)).jump = 0 := by rw [mix_jump]; ring
  exact ⟨u,le_of_not_gt fun k => negative_jump _ (V.mix_period _ _ h.per j.per) k u⟩

theorem unique_value (h : V.Negative s) (j : W.Negative t) : s = t := by
  by_contra n
  have d := V.symmetric h.per j.per
  rw [eigen_moment j.eqn,eigen_moment h.eqn,moment_comm W.v] at d
  have u := (mul_eq_zero.mp (show (s-t)*moment V.v W.v = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr n)
  have a := (h.combination j).2
  rw [energy_mix h.centered j.centered,eigen_moment j.eqn,u] at a
  linarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero j.jump) h.energy,
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.jump) j.energy]

theorem proportional (h : V.Negative s) (j : W.Negative t) (r : ℝ) :
    V.v r = (V.jump / W.jump) * W.v r := by
  obtain rfl := h.unique_value j
  have k := (h.combination j).1
  have z : (V.mix W W.jump (-V.jump)).v = 0 := by
    by_contra n
    have a : (V.mix W W.jump (-V.jump)).Negative s :=
      ⟨h.neg,V.mix_period _ _ h.per j.per,n,h.mix_eqn j _ _⟩
    exact a.jump k
  have m := congrFun z r
  simp only [mix,Pi.zero_apply] at m
  have d := j.jump
  field_simp
  linarith

end Negative
end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.Negative.unique_value
#print axioms MigrationGeometry.Carrier.Jet.Negative.proportional
