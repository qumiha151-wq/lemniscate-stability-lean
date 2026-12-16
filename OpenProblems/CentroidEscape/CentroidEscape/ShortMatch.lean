import CentroidEscape.ShortVelocity
import CentroidEscape.ShortCombined
import CentroidEscape.ShortRoot

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Metric
open scoped NNReal
theorem probes (i : Fin 3) : ‖F (near i)-F seed-δ • col i‖ ≤ δ/400 := by
  have h (j : Fin 3) (e : ‖F (near j)-δ • col j‖ ≤ (1:ℝ)/10^21) :
      ‖F (near j)-F seed-δ • col j‖ ≤ δ/400 := by
    rw [sub_right_comm]
    refine (norm_sub_le ..).trans ?_
    unfold δ at *
    linarith only [e,base_error]
  fin_cases i
  · exact h 0 first_error
  · exact h 1 second_error
  · exact last_probe

theorem samples (i : Fin 3) : ‖improve (near i)-improve seed‖ ≤ (1/50:ℝ)*δ := by
  have eq : improve (near i)-improve seed =
      δ • (unit i-B (col i))-B (F (near i)-F seed-δ • col i) := by
    simp only [improve,map_sub,map_smul,smul_sub,near]
    abel
  rw [eq]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos delta_pos]
  linarith only [mul_le_mul_of_nonneg_left (close_columns i) delta_pos.le,
    norm_B (F (near i)-F seed-δ • col i),probes i,delta_pos]

theorem fixed_iff (p : Three) : improve p=p ↔ F p=0 := by
  unfold improve
  rw [sub_eq_self,← map_zero B,injective.eq_iff,map_zero]

/-- The exact shooting equation. No differentiability in the shooting parameters
    and no bound on an inverse Jacobian occur in the fixed-point proof. -/
theorem matched :
    ∃ p ∈ closedBall seed (1/10^20), F p=0 ∧
      ∀ q ∈ closedBall seed (δ/2), F q=0 → q=p := by
  have res : ‖improve seed-seed‖ ≤ (2:ℝ)/10^21 := by
    simp only [improve,sub_sub_cancel_left,norm_neg]
    linarith only [base_error,norm_B (F seed)]
  obtain ⟨p,hp,sol,unique⟩ := Chord.fixed (r:=1/10^20) (L:=1/50)
    midpoint_control (by norm_num) samples (by norm_num) (by norm_num [δ])
    ⟨1/10,by norm_num⟩ (by change (1/10:ℝ)<1;norm_num)
    (by change _ ≤ (1/10:ℝ); norm_num [δ])
    (by change ‖improve seed-seed‖+(1/10:ℝ)*(1/10^20) ≤ 1/10^20;linarith)
  exact ⟨p,hp,(fixed_iff p).mp sol,fun q h hq => unique q h ((fixed_iff q).mpr hq)⟩

end CentroidEscape.Short
#print axioms CentroidEscape.Short.samples
#print axioms CentroidEscape.Short.matched
