import Migration.FourierCenterCharacter
import Migration.FourierSource226Bounds

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source226
open FourierWitness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem angle_zeroSpace : zeroSpaceCheck angle=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witnessC_zeroSpace : zeroSpaceCheck witnessC=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witnessB_zeroSpace : zeroSpaceCheck witnessB=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witnessA_zeroSpace : zeroSpaceCheck witnessA=true := by
  decide +kernel

theorem v_centerPoly_eval (t x : ℝ) :
    eval t x (centerPoly vSpec angle)=(((4398046511104:ℝ)*(vField t x).center:ℝ):ℂ) :=
  centerPoly_eval_of_check _ _ _ _ (by decide) (by decide) angle_zeroSpace

theorem w_centerPoly_eval (t x : ℝ) :
    eval t x (centerPoly wSpec angle)=(((4398046511104:ℝ)*(wField t x).center:ℝ):ℂ) :=
  centerPoly_eval_of_check _ _ _ _ (by decide) (by decide) angle_zeroSpace

theorem j_centerPoly_eval (t x : ℝ) :
    eval t x (centerPoly jSpec angle)=(((4398046511104:ℝ)*(jField t x).center:ℝ):ℂ) :=
  centerPoly_eval_of_check _ _ _ _ (by decide) (by decide) angle_zeroSpace

theorem c_centerPoly_eval (t x : ℝ) :
    eval t x (centerPoly cSpec witnessC)=(((4398046511104:ℝ)*(cField t x).center:ℝ):ℂ) :=
  centerPoly_eval_of_check _ _ _ _ (by decide) (by decide) witnessC_zeroSpace

theorem b_centerPoly_eval (t x : ℝ) :
    eval t x (centerPoly bSpec witnessB)=(((4398046511104:ℝ)*(bField t x).center:ℝ):ℂ) :=
  centerPoly_eval_of_check _ _ _ _ (by decide) (by decide) witnessB_zeroSpace

theorem a_centerPoly_eval (t x : ℝ) :
    eval t x (centerPoly aSpec witnessA)=(((4398046511104:ℝ)*(aField t x).center:ℝ):ℂ) :=
  centerPoly_eval_of_check _ _ _ _ (by decide) (by decide) witnessA_zeroSpace

theorem dc_centerPoly_eval (t x : ℝ) :
    eval t x (centerPoly dcSpec witnessC)=(((4398046511104:ℝ)*(dcField t x).center:ℝ):ℂ) :=
  centerPoly_eval_of_check _ _ _ _ (by decide) (by decide) witnessC_zeroSpace

theorem db_centerPoly_eval (t x : ℝ) :
    eval t x (centerPoly dbSpec witnessB)=(((4398046511104:ℝ)*(dbField t x).center:ℝ):ℂ) :=
  centerPoly_eval_of_check _ _ _ _ (by decide) (by decide) witnessB_zeroSpace

theorem da_centerPoly_eval (t x : ℝ) :
    eval t x (centerPoly daSpec witnessA)=(((4398046511104:ℝ)*(daField t x).center:ℝ):ℂ) :=
  centerPoly_eval_of_check _ _ _ _ (by decide) (by decide) witnessA_zeroSpace

end MigrationGeometry.NormalJacobi.Rounding.Input.Source226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source226.db_centerPoly_eval
