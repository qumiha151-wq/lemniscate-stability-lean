import Migration.Carrier.Macro.ModelEntries

/-! # Control two spatial orders and the derivative on both time scales -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Scale a b E)

theorem trial_gain : EntryBound 2 0 (scaled S (D.trial l)) := by
  apply entry_bound
  intro k
  obtain ⟨M,u,v⟩ := D.kernel_bounds l k
  have r := u.scale (show 0 ≤ 2/d from div_nonneg (by norm_num) D.rate.pos.le)
  refine ⟨_,r,fun i j x => ?_⟩
  rw [pow_zero,mul_one]
  change size j ^ 2 * ‖S.out (D.trial l i j (S.into x))‖ ≤ _
  rw [trial]
  split
  · exact two_orders S D.rate.pos (v j i.2).1 x
  simpa using mul_nonneg (r.nn (i.2-j.2)) (norm_nonneg x)

theorem damping_bound : EntryBound 0 0 (scaled S (D.damping l)) := by
  apply entry_bound
  intro k
  obtain ⟨M,u,v⟩ := D.kernel_bounds l k
  have r := u.scale (inv_nonneg.mpr D.rate.pos.le)
  refine ⟨_,r,fun i j x => ?_⟩
  rw [pow_zero,mul_one,one_mul]
  change ‖S.out (D.damping l i j (S.into x))‖ ≤ _
  rw [damping]
  split
  · rw [smul_apply,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      mul_assoc,le_inv_mul_iff₀ D.rate.pos,← mul_assoc]
    exact S.bound (v j i.2).2 x
  simpa using mul_nonneg (r.nn (i.2-j.2)) (norm_nonneg x)

end Law

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.trial_gain
#print axioms MigrationGeometry.Carrier.Macro.Law.damping_bound
