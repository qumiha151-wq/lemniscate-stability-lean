import SolitonClassification.Reflection.LatticeTurns

/-! # Chord distance to the nearest rotated support arc -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Rings
open Axes Oval

theorem approximate {m n : ℕ} {α : ℝ} (h : RationalTurn α m n) (θ : ℝ) :
    ∃ i : ℤ, dist (spin θ) (spin (i*α))≤π/n := by
  have k : (0:ℝ)<n := by exact_mod_cast h.2.1
  let δ := 2*π/(n:ℝ)
  have p : 0<δ := by unfold δ;positivity
  let b := round (θ/δ)
  obtain ⟨i,u⟩ := mesh h b
  refine ⟨i,?_⟩
  rw [←u]
  apply (spin_lip _ _).trans
  have q := mul_le_mul_of_nonneg_right (abs_sub_round (θ/δ)) p.le
  rw [←abs_of_pos p,←abs_mul,abs_of_pos p,sub_mul,div_mul_cancel₀ _ p.ne'] at q
  exact q.trans (le_of_eq (by unfold δ;ring))

theorem orbit_distance {f : ℝ → ℂ} {α : ℝ} {m n : ℕ}
    (h : RationalTurn α m n) (v : ∀ t, f (t+2)=spin α*f t) (θ t : ℝ)
    {z : ℂ} (u : ‖z‖≤D) :
    ∃ w∈range f, dist (spin θ*z) w≤π/n*D+dist z (f t) := by
  obtain ⟨i,k⟩ := approximate h θ
  refine ⟨_,⟨t+i*2,rfl⟩,?_⟩
  rw [integer_step v]
  apply (dist_triangle _ (spin (i*α)*z) _).trans
  rw [rotate_dist,dist_eq_norm,←sub_mul,norm_mul,←dist_eq_norm]
  exact add_le_add_left (mul_le_mul k u (norm_nonneg _) (by positivity)) _

end Rings

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.approximate
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.orbit_distance
