import Migration.Carrier.LapEnergy

/-! # Choose orientation and multiplicity once at the initial slice -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {F : ℝ → ℝ → ℂ} {X Y : ℝ → ℂ} {c x s t T : ℝ} {m n : ℤ}

theorem unit_lap (p : Embedded X) (u : |(m:ℝ)| = 1) : Embedded (lap m X) := by
  obtain ⟨w,l,h⟩ := p.chord
  refine ⟨periodic_lap p.per _,p.reg.comp (contDiff_const.mul contDiff_id),w,l,?_⟩
  intro s t i
  unfold lap
  rcases (abs_eq zero_le_one).mp u with y|y
  · rw [y,one_mul,one_mul]
    exact h _ _ i
  rw [y,neg_one_mul,neg_one_mul,norm_sub_rev]
  simpa only [neg_add,neg_add_cancel_right] using h (-(s+t)) t i

theorem choose_lap (p : Embedded X) (r : n ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ |(m:ℝ)| = |(n:ℝ)| ∧ Turns (lap m X) n ∧
      (Embedded (lap m X) ↔ |n| = 1) := by
  have h : ∃ m : ℤ, m ≠ 0 ∧ |(m:ℝ)| = |(n:ℝ)| ∧ Turns (lap m X) n := by
    rcases turning p with j|j
    · exact ⟨n,r,rfl,by simpa only [mul_one] using j.lap r⟩
    exact ⟨-n,neg_ne_zero.mpr r,by rw [Int.cast_neg,abs_neg],
      by simpa only [neg_mul_neg,mul_one] using j.lap (neg_ne_zero.mpr r)⟩
  obtain ⟨a,u,v,z⟩ := h
  refine ⟨a,u,v,z,fun i => unsigned i z,fun i => unit_lap p ?_⟩
  rw [v,← Int.cast_abs,i,Int.cast_one]

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.unit_lap
#print axioms MigrationGeometry.Carrier.Degree.choose_lap
