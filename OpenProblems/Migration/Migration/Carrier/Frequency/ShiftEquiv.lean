import Migration.Carrier.Frequency.ShiftedColumns

/-! # Neumann inversion after a sufficiently large shift of the principal part -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {U V : ℤ → ℂ} {n m : ℤ}
variable {L : ℝ}

theorem RegularMatrix.small (a : RegularMatrix U V) (h : |ξ| ≤ 1) :
    ∃ L, 1 ≤ L ∧ ‖perturb U V ξ L‖ < 1 := by
  have p : 0 ≤ mass U V := tsum_nonneg a.rapid.nn
  obtain ⟨L,l,t⟩ := loss_small h (show 0 < 1 / (1+mass U V) by positivity)
  have j : 0 ≤ ∑' n, weightLoss ξ L n :=
    tsum_nonneg fun n => (invDiag_pos l _ n).le.trans (diag_loss l _ n)
  refine ⟨L,l,(a.perturb_norm h l).trans_lt ?_⟩
  rw [lt_div_iff₀ (by positivity)] at t
  linarith

theorem small_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {B : E →L[ℂ] E} (p : ‖B‖ < 1) : ∃ A : E ≃L[ℂ] E, ∀ x, A x = x + B x := by
  have k : ‖-B‖ < 1 := by rwa [norm_neg]
  let u := Units.oneSub (-B) k
  refine ⟨ContinuousLinearEquiv.ofUnit u,fun x => ?_⟩
  change (u : E →L[ℂ] E) x = _
  rw [show (u : E →L[ℂ] E) = 1 - -B from Units.val_oneSub _ _,sub_neg_eq_add,
    add_apply,one_apply_eq_self]

structure Shift (U V : ℤ → ℂ) (ξ : ℝ) where
  matrix : RegularMatrix U V
  phase_bound : |ξ| ≤ 1
  L : ℝ
  large : 1 ≤ L
  A : CellSpace ≃L[ℂ] CellSpace
  basis : ∀ n, A (modes n) = modes n + (invDiag ξ L n : ℂ) • colVec U V ξ n

theorem RegularMatrix.shift (a : RegularMatrix U V) (h : |ξ| ≤ 1) : Nonempty (Shift U V ξ) := by
  obtain ⟨L,l,p⟩ := a.small h
  obtain ⟨A,d⟩ := small_equiv p
  exact ⟨a,h,L,l,A,fun n => (d _).trans (congrArg _ (a.perturb_basis h l n))⟩

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.RegularMatrix.small
#print axioms MigrationGeometry.Carrier.Frequency.small_equiv
#print axioms MigrationGeometry.Carrier.Frequency.RegularMatrix.shift
