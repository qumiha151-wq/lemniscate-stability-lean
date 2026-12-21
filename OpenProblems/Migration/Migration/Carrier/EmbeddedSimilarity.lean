import Migration.Carrier.ForceSimilarity

/-! # Embedded starts, periodic immersions and bending energy under similarities -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R : ℝ}
namespace Similarity
variable (S : Similarity)

theorem continuous (h : Continuous X) : Continuous (S.curve X) :=
  continuous_const.add (continuous_const.mul (continuous_const.mul h))

theorem smooth {n : ℕ∞ω} (h : ContDiff ℝ n X) : ContDiff ℝ n (S.curve X) :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.mul h))

theorem per (p : Function.Periodic X (2*π)) : Function.Periodic (S.curve X) (2*π) :=
  fun x => congrArg S.point (p x)

theorem regular (p : ∀ x, deriv X x ≠ 0) (x : ℝ) : deriv (S.curve X) x ≠ 0 := by
  rw [← norm_pos_iff,deriv_curve,lin_norm]
  exact mul_pos S.pos (norm_pos_iff.mpr (p x))

theorem embedded (h : Embedded X) : Embedded (S.curve X) := by
  obtain ⟨m,p,k⟩ := h.chord
  refine ⟨S.per h.per,S.smooth h.reg,S.scale*m,mul_pos S.pos p,?_⟩
  intro s t u
  have e : S.curve X (s+t)-S.curve X s = S.lin (X (s+t)-X s) := by
    unfold curve point lin
    rw [add_sub_add_left_eq_sub,mul_sub,mul_sub]
  rw [e,lin_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (k s t u) S.pos.le

theorem energy (X : ℝ → ℂ) : Repeat.energy (S.curve X) = S.scale⁻¹ * Repeat.energy X := by
  have b (s : ℝ) : density (data (S.curve X) s) = S.scale⁻¹ * density (data X s) := by
    rw [data,data,funext (S.deriv_curve X)]
    unfold lin
    rw [deriv_const_mul_field,deriv_const_mul_field]
    have j := Repeat.scaling (S.rot*deriv X s) (S.rot*deriv (deriv X) s) S.pos 1
    simp only [mul_one,one_pow,one_div] at j ⊢
    rw [j,density,density,cross,norm_mul,S.unit,one_mul]
  simp only [Repeat.energy,b,intervalIntegral.integral_const_mul,mul_div_assoc]

end Similarity
end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Similarity.embedded
#print axioms MigrationGeometry.Carrier.Gap.Similarity.energy
