import LengthGrowth.ActualFlow.RadiusPacking
import Mathlib.Analysis.Real.Pi.Bounds

/-! Combining sign moments with a quantitative deficit in the mass bound. -/

noncomputable section
namespace LengthGrowth.NashConstants

/-- Keep the actual first moment in the Nash estimate. The deficit left
in the Cauchy mass bound contributes three after normalization. -/
theorem combine_sign_moments_deficit {L V Q A B M I : ℝ}
    (l : 0<L) (v : 0<V) (q : 0≤Q) (a : 0<A) (b : 0<B) (m : 0<M)
    (total : V=A+B) (mass : M^2*V≤L*(A*B))
    (gn : 3*I^2≤(A^3+B^3)*Q)
    (nh : (16*Real.pi^2/27)*(A^3+B^3)≤M^4*Q)
    (deficit : V^2/M^2 ≤ Q*(L-M^2*(1/A+1/B))) :
    3*(L*I/V^2)^2+4*Real.pi*(L*I/V^2)+3≤L^2*Q/V := by
  have bandSq : (4*Real.pi*I)^2 ≤ (3*M^2*Q)^2 := by
    linarith only [mul_le_mul_of_nonneg_left gn (show 0≤16*Real.pi^2 by positivity),
      mul_le_mul_of_nonneg_right nh q]
  have band := le_of_sq_le_sq bandSq (by positivity)
  have save : V^3 ≤ L*Q*(L*(A*B)-M^2*V) := by
    calc
      _ = (M^2*V)*(V^2/M^2) := by field_simp
      _ ≤ (L*(A*B))*(V^2/M^2) := mul_le_mul_of_nonneg_right mass (by positivity)
      _ ≤ (L*(A*B))*(Q*(L-M^2*(1/A+1/B))) :=
        mul_le_mul_of_nonneg_left deficit (by positivity)
      _ = _ := by rw [total]; field_simp; ring
  have comb : 3*L^2*I^2 + 4*Real.pi*L*I*V^2 + 3*V^4 ≤ L^2*V^3*Q := by
    have ex : V^3 = A^3+B^3+3*V*(A*B) := by rw [total]; ring
    linarith only [mul_le_mul_of_nonneg_right band (show 0≤L*V^2 by positivity),
      mul_le_mul_of_nonneg_left gn (sq_nonneg L),
      mul_le_mul_of_nonneg_right save v.le, congrArg (fun x:ℝ => L^2*x*Q) ex]
  apply le_of_mul_le_mul_right (a:=V^4) _ (pow_pos v 4)
  calc
    _ = 3*L^2*I^2 + 4*Real.pi*L*I*V^2 + 3*V^4 := by field_simp
    _ ≤ L^2*V^3*Q := comb
    _ = _ := by field_simp

/-- The extra constant rules out a nonnegative rate up to energy 74. -/
theorem no_first_band_deficit {d q z : ℝ} (hz : 0≤z)
    (cap : d≤74)
    (fourth : 2*(q+(61/50)*(4*Real.pi^2))≤d*z)
    (nash : 3*z^2+4*Real.pi*z+3≤q) : False := by
  have hp : (157/50:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d2]
  have ds : d ≤ 8*Real.pi+49 := by linarith only [cap,hp]
  linarith only [fourth, nash, mul_le_mul_of_nonneg_right ds hz,
    sq_nonneg (z-49/12), pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 157/50) hp 2]

end LengthGrowth.NashConstants

#print axioms LengthGrowth.NashConstants.combine_sign_moments_deficit
#print axioms LengthGrowth.NashConstants.no_first_band_deficit
