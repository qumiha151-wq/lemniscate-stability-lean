import Migration.Carrier.SimpleNegative

/-! # The unique normalized smooth negative mode oriented by decreasing angle width -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable {V W : Jet} {s t : ℝ}

theorem Negative.unit (h : V.Negative s) :
    ∃ W : Jet, W.Negative s ∧ mass W.v = 1 ∧ W.jump < 0 := by
  have p := mass_pos V.cv h.per h.nz
  have r := Real.sqrt_pos.mpr p
  obtain ⟨x,b,d⟩ : ∃ x : ℝ, x^2 * mass V.v = 1 ∧ x * V.jump < 0 := by
    have i : (√(mass V.v))⁻¹ ^2 * mass V.v = 1 := by
      rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
    rcases lt_or_gt_of_ne h.jump with l|l
    · exact ⟨_,i,mul_neg_of_pos_of_neg (inv_pos.mpr r) l⟩
    exact ⟨-(√(mass V.v))⁻¹,by rw [neg_sq,i],
      mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr r)) l⟩
  have k : mass (V.mix V x 0).v = 1 := by
    have a := mass_mix V.cv V.cv x 0
    rw [b] at a
    simpa only [mix,mul_zero,zero_mul,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using a
  refine ⟨_,⟨h.neg,V.mix_period _ _ h.per h.per,?_,h.mix_eqn h _ _⟩,k,?_⟩
  · intro e
    rw [e] at k
    simp [mass,moment,prim] at k
  simpa [mix_jump] using d

theorem Negative.unique_unit (h : V.Negative s) (j : W.Negative t)
    (u : mass V.v = 1) (v : mass W.v = 1) (a : V.jump < 0) (b : W.jump < 0) : V.v = W.v := by
  have e := mass_mix W.cv W.cv (V.jump/W.jump) 0
  simp only [mul_zero,zero_mul,add_zero,v,mul_one,zero_pow (by decide : (2:ℕ) ≠ 0)] at e
  rw [← funext (h.proportional j),u] at e
  have k : V.jump / W.jump = 1 := by nlinarith [div_pos_of_neg_of_neg a b]
  rw [funext (h.proportional j)]
  simp [k]

theorem ground_state :
    ground < 0 ∧ ∃ V : Jet, V.Negative ground ∧ V.Centered ∧ ContDiff ℝ ∞ V.v ∧
      mass V.v = 1 ∧ V.jump < 0 ∧
      ∀ W : Jet, ∀ s, W.Negative s → s = ground ∧
        (∀ r, W.v r = (W.jump/V.jump) * V.v r) ∧ (mass W.v = 1 → W.jump < 0 → W.v = V.v) := by
  obtain ⟨A,u,n,e⟩ := ground_exists
  obtain ⟨V,h,b,d⟩ := Negative.unit (V := A) (s := ground) ⟨ground_neg,u.per,n,e⟩
  exact ⟨ground_neg,V,h,h.centered,h.smooth,b,d,fun W s j =>
    ⟨j.unique_value h,j.proportional h,fun v a => j.unique_unit h v b a d⟩⟩

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.Negative.unit
#print axioms MigrationGeometry.Carrier.Jet.ground_state
