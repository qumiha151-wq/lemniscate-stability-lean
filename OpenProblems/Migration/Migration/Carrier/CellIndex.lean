import Migration.Carrier.NegativeMode

/-! # The Morse index of the periodic Jacobi form is exactly one -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}

def mix (V W : Jet) (a b : ℝ) : Jet where
  v s := a * V.v s + b * W.v s
  u s := a * V.u s + b * W.u s
  w s := a * V.w s + b * W.w s
  z s := a * V.z s + b * W.z s
  r s := a * V.r s + b * W.r s
  dv s := ((V.dv s).const_mul a).add ((W.dv s).const_mul b)
  du s := ((V.du s).const_mul a).add ((W.du s).const_mul b)
  dw s := ((V.dw s).const_mul a).add ((W.dw s).const_mul b)
  dz s := ((V.dz s).const_mul a).add ((W.dz s).const_mul b)
  cr := (continuous_const.mul V.cr).add (continuous_const.mul W.cr)

theorem mix_period {W : Jet} (a b : ℝ) (u : Function.Periodic V.v (2*π))
    (v : Function.Periodic W.v (2*π)) : Function.Periodic (V.mix W a b).v (2*π) := by
  intro s
  simp only [mix,u s,v s]

theorem mix_jump (W : Jet) (a b : ℝ) : (V.mix W a b).jump = a * V.jump + b * W.jump := by
  simp only [jump,mix]
  ring

theorem one_constraint {W : Jet} (u : Function.Periodic V.v (2*π))
    (v : Function.Periodic W.v (2*π)) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (V.mix W a b).jump = 0 ∧
      0 ≤ (V.mix W a b).energy := by
  have e (a b) (j : (V.mix W a b).jump = 0) :=
    le_of_not_gt fun h => (V.mix W a b).negative_jump (V.mix_period a b u v) h j
  by_cases h : V.jump = 0
  · have j : (V.mix W 1 0).jump = 0 := by simp [mix_jump,h]
    exact ⟨1,0,.inl one_ne_zero,j,e _ _ j⟩
  have j : (V.mix W W.jump (-V.jump)).jump = 0 := by rw [mix_jump];ring
  exact ⟨W.jump,-V.jump,.inr (neg_ne_zero.mpr h),j,e _ _ j⟩

/-- A negative line exists. No plane is negative definite. The functional
detecting every negative field is the difference of the two angular variations. -/
theorem cell_index :
    (Function.Periodic bending.v (2*π) ∧ bending.energy < 0 ∧ bending.jump < 0) ∧
    (∀ V : Jet, Function.Periodic V.v (2*π) → V.energy < 0 → V.jump ≠ 0) ∧
    ∀ V W : Jet, Function.Periodic V.v (2*π) → Function.Periodic W.v (2*π) →
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ (V.mix W a b).energy := by
  refine ⟨⟨k_period,negative_mode,by rw [negative_width]; linarith [stress_pos]⟩,negative_jump,?_⟩
  intro V W q h
  obtain ⟨a,b,k,_,r⟩ := V.one_constraint q h
  exact ⟨a,b,k,r⟩

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.one_constraint
#print axioms MigrationGeometry.Carrier.Jet.cell_index
