import Migration.Carrier.InverseRayleigh

/-! # The optimal positive shift of the inverse quadratic form -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable {V W : Jet} {s t : ℝ}

def scores : Set ℝ := {a | ∃ V : Jet, V.UnitField ∧ a = -V.energy}
def best := sSup scores

theorem positive_score : ∃ a ∈ scores, 0 < a := by
  obtain ⟨V,h,e⟩ := bending.normalize bending_centered negative_mode
  have n : V.energy < 0 := neg_of_mul_neg_left (e.trans_lt negative_mode) (mass_nn _)
  exact ⟨_,⟨V,h,rfl⟩,neg_pos.mpr n⟩

theorem scores_bdd : BddAbove scores := by
  obtain ⟨D,_,j⟩ := energy_bound
  refine ⟨D,?_⟩
  rintro _ ⟨V,⟨c,q,_⟩,rfl⟩
  have h := j V c
  rw [q,mul_one] at h
  exact (neg_le_abs _).trans h

theorem best_pos : 0 < best := by
  obtain ⟨a,u,p⟩ := positive_score
  exact p.trans_le (le_csSup scores_bdd u)

def deficit (V : Jet) := V.energy + best * mass V.J

theorem deficit_nn (V : Jet) (h : V.Centered) : 0 ≤ V.deficit := by
  unfold deficit
  rcases lt_or_ge V.energy 0 with n|n
  · obtain ⟨W,w,d⟩ := V.normalize h n
    have g : -W.energy ≤ best := le_csSup scores_bdd (show -W.energy ∈ scores from ⟨W,w,rfl⟩)
    linarith [mul_le_mul_of_nonneg_right g (mass_nn V.J)]
  exact add_nonneg n (mul_nonneg best_pos.le (mass_nn _))

theorem deficit_small :
    ∃ A : ℕ → Jet, (∀ n, (A n).UnitField) ∧
      Tendsto (fun n => (A n).deficit) atTop (𝓝 0) := by
  obtain ⟨a,u,_⟩ := positive_score
  obtain ⟨x,_,r,t⟩ := exists_seq_tendsto_sSup (show scores.Nonempty from ⟨a,u⟩) scores_bdd
  change ∀ n, ∃ V : Jet, V.UnitField ∧ x n = -V.energy at t
  choose A h k using t
  refine ⟨A,h,?_⟩
  have m : (fun n => (A n).deficit) = fun n => best - x n := by
    funext n
    rw [deficit,(h n).2.1,k]
    ring
  rw [m]
  simpa only [best,sub_self] using tendsto_const_nhds (x := best) |>.sub r

theorem deficit_cross (h : V.Centered) (j : W.Centered) :
    (moment V.v W.J + best * moment V.J W.J)^2 ≤ V.deficit * W.deficit := by
  apply disc
  intro x y
  have z := deficit_nn _ (h.mix j x y)
  rw [deficit,energy_mix h j,J_mass] at z
  unfold deficit
  linarith

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.best_pos
#print axioms MigrationGeometry.Carrier.Jet.deficit_nn
#print axioms MigrationGeometry.Carrier.Jet.deficit_small
#print axioms MigrationGeometry.Carrier.Jet.deficit_cross
