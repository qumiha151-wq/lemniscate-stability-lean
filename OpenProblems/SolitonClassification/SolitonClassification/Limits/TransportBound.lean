import SolitonClassification.Limits.MomentTransport

/-! # One transport step costs only a linear factor in the order -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Frame
variable (d : Frame)

private theorem total_cost {n i j k : ℕ} (q : i+j+k≤6*n+6)
    (D F G : ℝ) (p : 0≤D) (u : 0≤F) (v : 0≤G) :
    |(n:ℝ)-1| * (64*D*F) + 64*D*G +
    i*(64*D*F) + j*(64*D*F) + k*(64*D*F) ≤ 512*(n+1:ℝ)*D*(F+G) := by
  have a : |(n:ℝ)-1| ≤ n+1 := by rw [abs_le];constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have b : (i:ℝ)+j+k ≤ 6*n+6 := by exact_mod_cast q
  have h := mul_le_mul_of_nonneg_right (add_le_add a b) (show 0≤64*D*F by positivity)
  linarith only [h,show 0≤64*(n+1:ℝ)*D*F by positivity,
    show 0≤(512*(n:ℝ)+448)*D*G by positivity]

theorem act_bound {n i j k N : ℕ} {P : Parts} {T : Reading} {D : ℝ}
    (h : d.Controlled P) (p : 0≤D) (m : d.Dom T (N+2) D)
    (a : i≤1) (b : i+j+k≤N) (s : N≤6*n+6) (f g : Wave) :
    |T (d.act P n i j k f g)| ≤ 512*(n+1:ℝ)*D*(‖f‖+‖g‖) := by
  simp only [act,map_add,map_smul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl) ?_
  simp only [abs_mul,Nat.abs_cast]
  exact (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h.w T N D p m i j k a b f) (abs_nonneg _))
    (h.z T N D p m i j k a b g))
    (mul_le_mul_of_nonneg_left (h.x T N D p m (i-1) j k (by omega) (by omega) f)
      (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left (h.e T N D p m i (j-1) k a (by omega) f)
      (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left (h.y T N D p m i j (k-1) a (by omega) f)
      (Nat.cast_nonneg _))).trans
    (total_cost (b.trans s) D _ _ p (norm_nonneg _) (norm_nonneg _))

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Frame.act_bound
