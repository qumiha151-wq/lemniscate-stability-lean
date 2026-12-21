import Migration.Carrier.NormalDifferential

/-! # Derive the moving normal differential and the uniform one-step bound on the long cylinder -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable (h : Control Y J δ) (r : Cyclic Y) (c : IsCompact J)
include h r c

theorem differential (g : Follows Y J) :
    ∃ R : CellPoint → RealJet →L[ℝ] ℝ, Coefficient J δ R ∧
      ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ τ, slowTime e τ ∈ J → ∀ x (V : ℝ → Jet) w,
        ContDiff ℝ ∞ (V τ).v → HasDerivAt (fun s => (V s).v x) w τ →
        HasDerivAt (fun s => weighted (perturb (track Y e) (lift Y e V) s) τ x)
          (‖da Y (slowTime e τ) (e*x)‖^4*w + (V τ).J x +
            e * R (e,x,slowTime e τ,e*x) (entries (V τ) x w)) 0 := by
  obtain ⟨R,b,m⟩ := normal_action h r c
  refine ⟨R,b,?_⟩
  intro e he u τ ht x V w d j
  have a := h.track_d r g he u ht (H := lift Y e V) (dressed_smooth _ (amplitude_smooth h.base ht) d)
    (moving_d (amplitude_time h.base ht x).differentiableAt j).differentiableAt
  rw [lift_fields h.base ht j] at a
  exact a.congr_deriv (m (e,x,slowTime e τ,e*x) ⟨he,ht⟩ _ _)

theorem error (g : Follows Y J) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ τ, slowTime e τ ∈ J →
      ∀ x (V : ℝ → Jet) w, HasDerivAt (fun s => (V s).v x) w τ →
        |linear (track Y e) (lift Y e V) τ x -
          (‖da Y (slowTime e τ) (e*x)‖^4*w + (V τ).J x)| ≤
          C*|e| * ‖entries (V τ) x w‖ := by
  obtain ⟨R,b,m⟩ := normal_action h r c
  obtain ⟨C,p,d⟩ := b.bound
  refine ⟨C,p,?_⟩
  intro e he u τ ht x V w j
  let q := (e,x,slowTime e τ,e*x)
  have hq : q ∈ region J δ := ⟨he,ht⟩
  rw [linear,h.base.track_fields g u ht,lift_fields h.base ht j]
  have l := m q hq (V τ) w
  dsimp only [q] at l
  rw [l,add_sub_cancel_left,abs_mul,mul_comm C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (((R q).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (d q hq u) (norm_nonneg _))) (abs_nonneg _)

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.differential
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.error
