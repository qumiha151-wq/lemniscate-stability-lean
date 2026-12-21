import Migration.Carrier.NormalInteractionSmooth

/-! # Two matrix coefficients for the undifferentiated and differentiated amplitudes -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

def plain (Y : ℝ → ℝ → ℂ) (q : CellPoint) (b : RealJet) :=
  main (da Y q.2.2.1 q.2.2.2) (matrix q.2.1 b)

def correction (Y : ℝ → ℝ → ℂ) (q : CellPoint) (b : RealJet) :=
  mix (shifts Y q) (matrix q.2.1 b)

def baseMap (Y : ℝ → ℝ → ℂ) (q : CellPoint) := fderiv ℝ (plain Y q) 0
def driftMap (Y : ℝ → ℝ → ℂ) (q : CellPoint) := fderiv ℝ (correction Y q) 0

variable {q : CellPoint} (d : RegularOn Y J) (ht : q.2.2.1 ∈ J)
include d ht

theorem plain_smooth : ContDiffAt ℝ ∞ (Function.uncurry (plain Y)) (q,0) := by
  have j : ContDiffAt ℝ ∞ Prod.fst (q,(0:RealJet)) := contDiffAt_fst
  have m := (matrix_smooth.contDiffAt.comp _ j.snd.fst).clm_apply contDiffAt_snd
  have a := (da_smooth (d.smooth _ ht q.2.2.2)).comp
    (f := fun p : CellPoint × RealJet => p.1.2.2) (q,0) j.snd.snd
  exact main_smooth a m

theorem correction_smooth : ContDiffAt ℝ ∞ (Function.uncurry (correction Y)) (q,0) := by
  have j : ContDiffAt ℝ ∞ Prod.fst (q,(0:RealJet)) := contDiffAt_fst
  have m := (matrix_smooth.contDiffAt.comp _ j.snd.fst).clm_apply contDiffAt_snd
  have a := (shifts_smooth (q := q) d ht).comp (q,0) j
  exact mix_smooth a m

theorem baseMap_apply (b : RealJet) : baseMap Y q b = plain Y q b := by
  apply section_linear (plain_smooth d ht)
  intro s a
  rw [plain,plain,map_smul,main_smul]

theorem driftMap_apply (b : RealJet) : driftMap Y q b = correction Y q b := by
  apply section_linear (correction_smooth d ht)
  intro s a
  rw [correction,correction,map_smul,(mix_smul _ _ _).2]

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.plain_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.correction_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.baseMap_apply
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.driftMap_apply
