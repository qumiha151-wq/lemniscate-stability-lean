import Migration.FluxFinal
import Migration.ClockworkPlan

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Archive

private theorem positive_ticks :
    LabelTable.rows.all (fun r => decide (0 < LabelRate.ticks r)) = true := by
  decide +kernel

theorem root_positive (i : ℕ) (hi : i ≤ 453) : 0 < referenceRoot i := by
  let j : Fin 454 := ⟨453-i,by omega⟩
  have ok : 0 < LabelRate.ticks (LabelTable.row j) :=
    of_decide_eq_true (List.all_eq_true.mp positive_ticks _ (List.get_mem _ _))
  change 0 < LabelRate.root j.val
  rw [LabelRate.root_ticks,LabelRate.sample_eq]
  exact div_pos (Nat.cast_pos.mpr ok) (by norm_num)

variable {a : Archive} {b : ℕ → Account}

/-- All scalar costs, clock and closure bounds used in the comparison
of restarted flows follow from the finite archive hypotheses. -/
theorem Funding.plan (f : a.Funding b) (c : a.Checks) (cover : a.Covered) :
    Panel.Plan (a.P cover.small) referenceRoot := by
  have h := c.all cover.small
  refine ⟨AngularPiece.zero _ _,fun i _ => clocks _ _ i,a.aligned cover.small,?_,
    fun _ hi _ hs => h.lower hi hs,?_⟩
  · intro j hj
    refine (a.P cover.small j).paid_allowance (a.bending cover.small h cover.energy hj)
      (by omega) ?_ (h.source hj (f.sources c cover.small j hj))
    apply le_trans _ (LabelRate.prefix (j:=j) (by omega))
    unfold Panel.charge
    apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have le := Finset.mem_range.mp hi
    have width : (a.P cover.small i).S = LabelRate.h (453-i) :=
      a.widths cover.small i (by omega)
    unfold Panel.bill referenceRoot
    rw [width]
  · have tests : ∀ j ≤ 453, (a.pieces cover.small j).Inputs (b j) ∧
        Fits (b j) (a.pieces cover.small j).S j := by
      intro j hj
      obtain ⟨e,t⟩ := f.rows j hj
      rw [← a.widths cover.small j hj] at e t
      refine ⟨e.inputs ?_,t⟩
      intro s x
      rw [a.angles cover.small j hj,a.widths cover.small j hj]
      exact a.encoded_eq hj s x
    have start : ‖centreDir (a.pieces cover.small 453).f (a.pieces cover.small 453).S‖ ≤
        31/10^34 := by
      rw [centreDir_initial (a.raw cover.small),norm_neg]
      exact discarded_le_1296e36.trans (by norm_num)
    have incoming := f.linked.means h (a.seams cover.small) start tests
    intro j hj s hs
    have t := tests j hj
    exact (t.1.transfer t.2 _ (incoming j hj) (fun _ hu => h.upper hj hu)
      (fun _ hu => h.localLower hj hu) s hs).2.trans t.2.small

end Archive
end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.root_positive
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.plan
