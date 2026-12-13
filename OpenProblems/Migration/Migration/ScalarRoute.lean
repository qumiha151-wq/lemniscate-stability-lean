import Migration.ScalarArchive
import Migration.ScalarSource


noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false


open AngularPiece


namespace Archive

variable (a : Archive) (small : a.Small)

/-- Integral of squared angle slope on the fixed parameter interval.
Uniform pointwise control of that slope is unnecessary. -/
def Energy : Prop := ∀ j ≤ 453, ∀ s ∈ Ioc 0 (LabelRate.h (453-j)),
  jetEn 1 (a.p j s) ≤ 42000

def P : ℕ → Panel := panels (a.pieces small) 453

theorem aligned (i : ℕ) (hi : i < 453) : (a.P small i).Joins (a.P small (i+1)) :=
  AngularPiece.joins _ _ hi (a.seams small i hi)

theorem base : (a.P small 453).b (a.P small 453).S = curve 0 := by
  let F := a.pieces small
  have sc : (F 453).radius (right F 453 453) (F 453).S = 8 := AngularPiece.scale F 453
  change atOrigin ((F 453).f (F 453).S) ((F 453).radius (right F 453 453) (F 453).S)
    ((F 453).center (right F 453 453) (F 453).S) = _
  rw [sc,mean_end,show (F 453).f (F 453).S = rawInitial from a.raw small,atOrigin_initial]

theorem bending (h : AllPass (a.pieces small)) (e : a.Energy) {j : ℕ} (hj : j ≤ 453) :
    (a.P small j).Bending := by
  let F := a.pieces small
  intro s hs
  change s ∈ Ioc 0 (a.pieces small j).S at hs
  have b := h.lower hj (Ioc_subset_Icc_self hs)
  have low : 1/3 ≤ 1 - ‖centreDir (F j).f s‖ := by
    unfold F
    linarith only [a.small_ico small j hj s hs]
  have z : jetEn 1 ((F j).f s) ≤ 42000 := by
    rw [a.widths small j hj] at hs
    unfold F
    rw [a.angles small j hj]
    exact e j hj s hs
  refine z.trans (le_trans (b:=400^2 * ((15:ℝ)/2 * (1/3)^3)) (by norm_num) ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul b
    (pow_le_pow_left₀ (by norm_num) low 3) (by norm_num)
    (le_trans (by norm_num) b)) (by norm_num)

theorem step (h : AllPass (a.pieces small)) (e : a.Energy)
    {j : ℕ} (hj : j ≤ 453) (src : (a.pieces small j).Source j)
    (tube : Panel.Tube (a.P small) referenceRoot j) :
    Segment ((a.P small j).seen 0) ((a.P small j).seen (a.P small j).S) (Panel.allowance j) := by
  have hg := Panel.growth (a.P small) referenceRoot (j:=j) (AngularPiece.zero _ _)
    (fun i _ => clocks _ _ i) (fun i hi => a.aligned small i (by omega)) tube
  refine (a.P small j).with_allowance (a.bending small h e hj) (by omega)
    hg ?_ (h.source hj src)
  apply le_trans _ (LabelRate.prefix (j:=j) (by omega))
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have le := Finset.mem_range.mp hi
  have width : (a.P small i).S = LabelRate.h (453-i) := a.widths small i (by omega)
  unfold Panel.bill referenceRoot
  rw [width]

end Archive


end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.aligned
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.base
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.bending
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.step
