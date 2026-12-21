import Migration.Carrier.JacobianPeriod

/-! # Smooth quotients of periodic differences and uniform bounds on the entire cylinder -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : Set ℝ} {δ : ℝ} {R : CellPoint → F}

theorem coefficient_of_multiple {u : ℝ → ℝ} (c : IsCompact J)
    (s : ∀ p ∈ region J δ, ContDiffAt ℝ ∞ R p) (a : ∀ e, e ≠ 0 → u e ≠ 0)
    {f : CellPoint → F} (r : ∀ e, Repeats (fun q => f (e,q)))
    (m : ∀ p ∈ region J δ, f p = u p.1 • R p) : Coefficient J δ R := by
  have w (e : ℝ) (he : e ∈ Icc (-δ) δ) (b : e ≠ 0) (t : ℝ) (ht : t ∈ J) (x y : ℝ) :
      R (e,x,t,y) = (u e)⁻¹ • f (e,x,t,y) := by
    rw [m _ ⟨he,ht⟩,inv_smul_smul₀ (a e b)]
  refine ⟨s,compact_jets (isCompact_Icc.prod (compact_box c)) (fun p hp =>
    s p ⟨hp.1,hp.2.2.1⟩),?_,?_⟩
  · intro e he b t ht y x
    simp only [w e he b t ht,(r e).fast t y x]
  · intro e he b t ht x y
    simp only [w e he b t ht,(r e).slow x t y]

theorem Coefficient.bound (d : Coefficient J δ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ region J δ, p.1 ≠ 0 → ‖R p‖ ≤ M := by
  obtain ⟨C,b⟩ := d.jets.zero
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  rintro ⟨e,x,t,a⟩ ⟨he,ht⟩ u
  obtain ⟨y,h,l⟩ := (d.fast e he u t ht a).exists_mem_Ico Real.two_pi_pos x 0
  obtain ⟨z,j,v⟩ := (d.slow e he u t ht y).exists_mem_Ico Real.two_pi_pos a 0
  rw [zero_add] at h j
  change R (e,x,t,a) = R (e,y,t,a) at l
  change R (e,y,t,a) = R (e,y,t,z) at v
  rw [l,v]
  exact (b (e,y,t,z) ⟨he,Ico_subset_Icc_self h,ht,Ico_subset_Icc_self j⟩).trans (le_max_right ..)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.coefficient_of_multiple
#print axioms MigrationGeometry.Carrier.Modulation.Coefficient.bound
