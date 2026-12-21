import Migration.Carrier.BestConstant

/-! # Index one forces maximizing sequences with a fixed sign to coalesce -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable {V W : Jet} {s t : ℝ}

theorem reverse_pair (h : V.UnitField) (j : W.UnitField) (p : 0 ≤ s)
    (a : V.energy ≤ -s) (b : W.energy ≤ -s) :
    moment V.v W.J ≤ -s := by
  have t : (V.mix W W.jump (-V.jump)).jump = 0 := by rw [mix_jump]; ring
  have n : 0 ≤ (V.mix W W.jump (-V.jump)).energy :=
    le_of_not_gt fun e => negative_jump _ (V.mix_period _ _ h.1.per j.1.per) e t
  rw [energy_mix h.1 j.1] at n
  have u := mul_le_mul_of_nonneg_left a (sq_nonneg W.jump)
  have v := mul_le_mul_of_nonneg_left b (sq_nonneg V.jump)
  have k := mul_nonneg p (sq_nonneg (V.jump-W.jump))
  apply le_of_mul_le_mul_left _ (mul_pos_of_neg_of_neg h.2.2 j.2.2)
  linarith

theorem join_bound (h : V.UnitField) (j : W.UnitField) (p : 0 ≤ s)
    (a : V.energy ≤ -s) (b : W.energy ≤ -s) :
    best * mass (V.mix W 1 (-1)).J ≤ 4*(best-s) := by
  have z := deficit_nn _ (h.1.mix j.1 1 1)
  rw [deficit,energy_mix h.1 j.1,J_mass,h.2.1,j.2.1] at z
  rw [J_mass,h.2.1,j.2.1]
  linarith [reverse_pair h j p a b]

theorem close_fields :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ V W : Jet, V.UnitField → W.UnitField →
      V.deficit < η → W.deficit < η → ∀ s, dist (V.v s) (W.v s) < ε := by
  obtain ⟨D,p,h⟩ := point_bound
  intro ε e
  have r := best_pos
  let η := min best (best*ε^2/(8*D))
  have i : 0 < η := by unfold η; positivity
  refine ⟨η,i,fun V W a b u v s => ?_⟩
  rw [deficit,a.2.1] at u
  rw [deficit,b.2.1] at v
  have m := join_bound a b (sub_nonneg.mpr (show η ≤ best from min_le_left _ _))
    (by linarith) (by linarith)
  have k := h _ (a.1.mix b.1 1 (-1)) s
  rw [show (V.mix W 1 (-1)).v s = V.v s - W.v s by simp [mix,sub_eq_add_neg]] at k
  have t : η * (8*D) ≤ best*ε^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have d : (V.v s - W.v s)^2 < ε^2 := by
    apply lt_of_mul_lt_mul_left _ r.le
    linarith [mul_le_mul_of_nonneg_left m p.le,mul_le_mul_of_nonneg_left k r.le,
      mul_pos r (sq_pos_of_pos e)]
  rw [Real.dist_eq]
  exact (sq_lt_sq.mp d).trans_eq (abs_of_pos e)

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.reverse_pair
#print axioms MigrationGeometry.Carrier.Jet.join_bound
#print axioms MigrationGeometry.Carrier.Jet.close_fields
