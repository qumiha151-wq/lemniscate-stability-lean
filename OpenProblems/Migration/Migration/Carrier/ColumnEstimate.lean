import Migration.Carrier.ColumnDifferential

/-! # An all-orders periodic coefficient for the delicate quadratic first-column error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

def sensitive (Y : ℝ → ℝ → ℂ) (p : CellPoint) := Scale.jacZ p.2.1 p.1 (sample Y p)

variable (h : Control Y J δ) (r : Cyclic Y)
include h r

theorem Control.sensitive (c : IsCompact J) : Coefficient J δ (Modulation.sensitive Y) := by
  have d : ∀ p ∈ region J δ, ContDiffAt ℝ ∞ (Modulation.sensitive Y) p := fun p hp =>
    (h.base.sample_smooth (p := p) hp.2).jacZ contDiffAt_fst contDiffAt_snd.fst
      (h.base.regular _ hp.2 _) (h.full r hp)
  refine ⟨d,compact_jets (isCompact_Icc.prod (compact_box c))
    (fun p hp => d p ⟨hp.1,hp.2.2.1⟩),?_,?_⟩
  · intro e _ _ t _ a x
    simp only [Modulation.sensitive,sample_fast Y e t a x]
    exact Scale.jacZ_period _ _ _
  · intro e _ _ t _ x a
    simp only [Modulation.sensitive,r.sample_slow e x t a]

theorem Control.column (p : CellPoint) (hp : p ∈ region J δ) (z : ℂ) :
    jac p.2.1 (expanded Y p) (Scale.column z) =
      p.1 * Scale.principalZ (sample Y p).z (sample Y p).a z p.2.1 +
        p.1^2 * Modulation.sensitive Y p z :=
  Scale.first_column (D := sample Y p) (e := p.1) (h.base.regular _ hp.2 _) (h.full r hp) rfl _ _

theorem Control.column_bound (c : IsCompact J) (g : Follows Y J) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ τ, slowTime e τ ∈ J → ∀ x z,
      |jac x (fields (track Y e) τ x) (Scale.column z) -
        e * Scale.principalZ (da Y (slowTime e τ) (e*x)) (da (da Y) (slowTime e τ) (e*x)) z x|
        ≤ C*e^2*‖z‖ := by
  obtain ⟨M,i,j⟩ := (h.sensitive r c).bound
  refine ⟨M,i,?_⟩
  intro e he b τ ht x z
  let p := (e,x,slowTime e τ,e*x)
  have hp : p ∈ region J δ := ⟨he,ht⟩
  rw [h.base.track_fields g b ht]
  change |jac p.2.1 (expanded Y p) (Scale.column z) -
    p.1 * Scale.principalZ (sample Y p).z (sample Y p).a z p.2.1| ≤ M*p.1^2*‖z‖
  rw [h.column r p hp,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _),
    mul_comm M,mul_assoc]
  exact mul_le_mul_of_nonneg_left (((Modulation.sensitive Y p).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (j p hp b) (norm_nonneg _))) (sq_nonneg _)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Control.sensitive
#print axioms MigrationGeometry.Carrier.Modulation.Control.column
#print axioms MigrationGeometry.Carrier.Modulation.Control.column_bound
