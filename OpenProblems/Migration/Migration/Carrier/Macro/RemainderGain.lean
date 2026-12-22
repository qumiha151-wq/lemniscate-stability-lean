import Migration.Carrier.Macro.GapConvolution

/-! # Gain one frequency power on each time scale and lose just one across scales -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

namespace Law
variable (D : Law a b d)
variable (l : a ≤ b)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

theorem remainder_trace : EntryBound 0 1 (D.remainder l) := by
  apply entry_bound
  intro k
  obtain ⟨M,s,u⟩ := D.remainder_envelope l k
  refine ⟨M,s,fun i j x => ?_⟩
  obtain ⟨B,_,p,r⟩ := u i j
  rw [pow_one,pow_zero,one_mul]
  exact (D.remainder_sum l i j x).norm_le_of_bounded (p.mul_right ‖x‖) (fun n => r n x)

include V in
theorem remainder_gain : EntryBound 1 0 (scaled S (D.remainder l)) := by
  apply entry_bound
  intro k
  obtain ⟨M,s,u⟩ := D.gap_bound k
  obtain ⟨N,t,v⟩ := D.kernel_bounds l (k+2)
  have nn : 0 ≤ 2/d := div_nonneg (by norm_num) D.rate.pos.le
  obtain ⟨p,w⟩ := join_major s (major_shift (t.scale nn))
  refine ⟨_,p,fun i j x => ?_⟩
  rw [pow_one,pow_zero,mul_one]
  have a0 := (S.out.hasSum (D.remainder_sum l i j (S.into x))).const_smul (size j : ℂ)
  rw [show scaled S (D.remainder l) i j x = S.out (D.remainder l i j (S.into x)) by rfl]
  have z : ∀ y : E, ‖(size j:ℂ) • y‖ = size j * ‖y‖ := by
    intro y
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (size_pos _).le]
  rw [← z]
  apply a0.norm_le_of_bounded ((w i.2 j.2).mul_right ‖x‖)
  intro n
  rw [z,← V.out]
  apply (mul_le_mul_of_nonneg_left (V.bound _ _) (size_pos _).le).trans
  have r := two_orders S D.rate.pos (v j n).1 x
  have y := mul_le_mul_of_nonneg_right (u i j n)
    (norm_nonneg (S.out (D.kernel l j n (S.into x))))
  have h := mul_le_mul_of_nonneg_left r (mul_nonneg (s.nn (i.2-n)) (sq_nonneg (wt (n-j.2))))
  apply (mul_le_mul_of_nonneg_left y (size_pos j).le).trans
  linarith only [h]

end Law

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.remainder_gain
#print axioms MigrationGeometry.Carrier.Macro.Law.remainder_trace
