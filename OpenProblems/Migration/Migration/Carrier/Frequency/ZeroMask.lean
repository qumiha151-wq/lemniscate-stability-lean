import Migration.Carrier.Frequency.TranslationKernel

/-! # Remove precisely the zero eigenvalues, without choosing an ordering or multiplicity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {k : ℕ} {f : ℝ → ℂ}

def mask {I F : Type*} [Zero F] (μ : I → ℝ) (x : I → F) (i : I) :=
  if μ i = 0 then 0 else x i

theorem mask_twice {I F : Type*} [Zero F] (μ : I → ℝ) (x : I → F) :
    mask μ (mask μ x) = mask μ x := by
  funext i
  unfold mask
  split <;> rfl

theorem mask_bound {I F : Type*} [NormedAddCommGroup F] {w μ : I → ℝ} {x : I → F}
    (a : ∀ i, 0 ≤ w i) (s : OrderSum w k x) :
    OrderSum w k (mask μ x) ∧ orderNorm w k (mask μ x) ≤ orderNorm w k x := by
  have d (i) : w i ^ k * ‖mask μ x i‖ ≤ w i ^ k * ‖x i‖ := by
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (a i) _)
    unfold mask
    split
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  have j := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (a i) _) (norm_nonneg _)) d s
  exact ⟨j,j.tsum_le_tsum d s⟩

theorem periodic_mask (B : JacobiBasis 0) (c : Continuous f) :
    analyze 0 B.F (cf 0 (removeC f)) = mask B.μ (analyze 0 B.F (cf 0 f)) := by
  funext i
  rw [B.analyze_pairing (by simp) (removeC_cont c),mask]
  split
  · next e =>
      have a := B.eigen i
      rw [e] at a
      exact (zero_translation a).pair_zero (removeC_cont c) (removeC_centered c)
  · next e =>
      rw [B.analyze_pairing (by simp) c]
      have h := (correction_translation f).pair_zero (B.eigen i).cont
        (periodic_centered (B.eigen i) e)
      rw [← pairing_symm (B.F i) (correction f)] at h
      have y : pairing (B.F i) (correction f) = 0 := by
        simpa using congrArg conj h
      exact (pairing_add (B.eigen i).cont c (correction_cont f)).trans (by rw [y,add_zero])

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.mask_bound
#print axioms MigrationGeometry.Carrier.Frequency.periodic_mask
