import Migration.Carrier.CenteredFields

/-! # Bounding the inverse Rayleigh quotient and the pointwise solution -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}


theorem energy_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ V : Jet, V.Centered → |V.energy| ≤ D * mass V.J := by
  obtain ⟨C,p,h⟩ := uniform_inverse
  refine ⟨C*(2*π),by positivity,fun V u => ?_⟩
  let L := area (2*π) V.J
  have q : |V.energy| ≤ C * L * L :=
    (prim_le (V.cv.mul V.cJ) ⟨period_pos.le,le_rfl⟩).trans
      (area_mul V.cv V.cJ period_pos.le (fun s _ => h V u s))
  rw [mul_assoc,← sq] at q
  rw [mul_assoc]
  exact q.trans (mul_le_mul_of_nonneg_left (area_sq V.cJ) p.le)

theorem point_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ V : Jet, V.Centered → ∀ s, V.v s ^2 ≤ D * mass V.J := by
  obtain ⟨C,p,h⟩ := uniform_inverse
  refine ⟨C^2*(2*π),by positivity,fun V u s => ?_⟩
  have z := pow_le_pow_left₀ (abs_nonneg _) (h V u s) 2
  rw [sq_abs,mul_pow] at z
  rw [mul_assoc]
  exact z.trans (mul_le_mul_of_nonneg_left (area_sq V.cJ) (sq_nonneg C))

theorem mass_J_pos (h : V.Centered) (n : V.energy < 0) : 0 < mass V.J := by
  apply mass_pos V.cJ (V.period_J h.per)
  intro e
  apply n.ne
  simp [energy,e]

def UnitField (V : Jet) : Prop := V.Centered ∧ mass V.J = 1 ∧ V.jump < 0

theorem normalize (h : V.Centered) (n : V.energy < 0) :
    ∃ W : Jet, W.UnitField ∧ W.energy * mass V.J = V.energy := by
  have p := V.mass_J_pos h n
  have r := Real.sqrt_pos.mpr p
  have j := V.negative_jump h.per n
  obtain ⟨x,b,d⟩ : ∃ x : ℝ, x^2 * mass V.J = 1 ∧ x * V.jump < 0 := by
    have i : (√(mass V.J))⁻¹ ^2 * mass V.J = 1 := by
      rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
    rcases lt_or_gt_of_ne j with l|l
    · exact ⟨_,i,mul_neg_of_pos_of_neg (inv_pos.mpr r) l⟩
    exact ⟨-(√(mass V.J))⁻¹,by rw [neg_sq,i],
      mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr r)) l⟩
  refine ⟨V.mix V x 0,⟨h.mix h _ _,?_,?_⟩,?_⟩
  · simp [J_mass,b]
  · simpa [mix_jump] using d
  rw [energy_mix h h]
  linear_combination V.energy * b

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.energy_bound
#print axioms MigrationGeometry.Carrier.Jet.point_bound
#print axioms MigrationGeometry.Carrier.Jet.normalize
