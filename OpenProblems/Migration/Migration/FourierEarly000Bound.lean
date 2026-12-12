import Migration.FourierEarly000CachedWordR
import Migration.FourierEarly000CachedWordI
import Migration.FourierEarlySquareIntegral
import Migration.FourierPartitionTotal

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw FourierWitness FourierWitness.Radix
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

set_option exponentiation.threshold 512

abbrev vPoly := centerPoly vSpec angle
private theorem vEval : toComplex vWord=(place 320 (10*29577+3697):ℂ)*radixEval (radix 320) (by dsimp [radix];positivity) 29577 vPoly := by
  rw [←v_pack]
  exact pack_eval_nat _ _ _ _ _ _ (raw_bound angle_box le_rfl le_rfl)

abbrev wPoly := centerPoly wSpec angle
private theorem wEval : toComplex wWord=(place 320 (10*29577+3697):ℂ)*radixEval (radix 320) (by dsimp [radix];positivity) 29577 wPoly := by
  rw [←w_pack]
  exact pack_eval_nat _ _ _ _ _ _ (raw_bound angle_box le_rfl le_rfl)

abbrev hPoly := centerPoly hSpec square
private theorem hEval : toComplex hWord=(place 320 (10*29577+3697):ℂ)*radixEval (radix 320) (by dsimp [radix];positivity) 29577 hPoly := by
  rw [←h_pack]
  exact pack_eval_nat _ _ _ _ _ _ (raw_bound square_box le_rfl le_rfl)

theorem exact_weight : weight (coeff.polynomial vPoly wPoly hPoly)=(118179381145043530689272508426050942426016850979685522144539805290569299719985945815963140096:ℝ) := by
  have cap:=coeff.size (center_cap _ _ _ v_count) (center_cap _ _ _ w_count) (center_cap _ _ _ h_count)
  have small : (coeff.quartic:ℝ)*((329391442077938956197888:ℕ):ℝ)^4+coeff.gradient*((65633990561076854976585662464:ℕ):ℝ)^2+coeff.witness*((107868960741:ℕ):ℝ)^2+coeff.constant<(offset 320:ℝ) := by
    exact_mod_cast (show coeff.quartic*329391442077938956197888^4+coeff.gradient*65633990561076854976585662464^2+coeff.witness*107868960741^2+coeff.constant<offset 320 by decide +kernel)
  have raw:=coeff.weight_from_raw_word 320 29577 10 3697 22 vPoly wPoly hPoly vWord wWord hWord (by decide) (by decide) (by decide)
    (center_grid _ _ _ _ angle_box) (center_grid _ _ _ _ angle_box) (center_grid _ _ _ _ square_box) vEval wEval hEval (cap.trans_lt small)
  rw [residual_eq] at raw
  exact exact_weight_total 320 22 residualWord (weight (coeff.polynomial vPoly wPoly hPoly)) 82635684578316513865127163937378939961594728518022286678600691821643859408467583198386192384 35543696566727016824145344488672002464422122461663235465939113468925440311518362617576947712 118179381145043530689272508426050942426016850979685522144539805290569299719985945815963140096 (by decide) raw (cap.trans_lt small) normR normI (by decide +kernel)

def firstRow : RiccatiRows.Row := ⟨395567657276440,304263802256306,137438953472,274877906944,6940784602340⟩
def secondRow : RiccatiRows.Row := ⟨395665707046433,303750104557437,137438953472,274877906944,6940784373245⟩
def fallback (j : Fin 2) := if j=0 then firstRow else secondRow
theorem registered (j : Fin 2) : RiccatiRows.rows[0+j.val]?=some (fallback j) := by fin_cases j <;> rfl
theorem budget (j : Fin 2) : ((118179381145043530689272508426050942426016850979685522144539805290569299719985945815963140096+3898693828262593264051656991194340220233301929050214196736186758903704705344357494653970284544:ℝ)/539967800621463395473314928085590750500379450167212180847358905273385405756937294156237111296)+1/100≤RiccatiRows.EarlyFallback.envelope (fallback j) := by
  fin_cases j <;> norm_num [fallback,firstRow,secondRow,RiccatiRows.EarlyFallback.envelope,RiccatiRows.EarlyFallback.num,RiccatiRows.EarlyFallback.den,RiccatiRows.scale]

def clock : ℝ := ((1024:ℕ):ℝ)/((264437:ℕ):ℝ)
def vProfile (t y : ℝ) := spatialField angle 144115188075855872 1 t clock y
private theorem vValue (t y : ℝ) : eval t (clock*y) vPoly=(((vSpec.grid:ℝ)*vProfile t y:ℝ):ℂ) := by
  have z:=exact_center vSpec angle _ v_count angle_zero (by decide) (by decide) t (clock*y)
  rw [show (rawField vSpec angle t (clock*y)).actual=vProfile t y from rawField_actual_spatial vSpec angle t y (by decide) (by decide) (by decide)] at z
  exact z
def wProfile (t y : ℝ) := spatialField angle 144115188075855872 2 t clock y
private theorem wValue (t y : ℝ) : eval t (clock*y) wPoly=(((wSpec.grid:ℝ)*wProfile t y:ℝ):ℂ) := by
  have z:=exact_center wSpec angle _ w_count angle_zero (by decide) (by decide) t (clock*y)
  rw [show (rawField wSpec angle t (clock*y)).actual=wProfile t y from rawField_actual_spatial wSpec angle t y (by decide) (by decide) (by decide)] at z
  exact z
theorem full_period_budget (j : Fin 2) (t y : ℝ) : earlyPotential (vProfile t y) (wProfile t y)+1/100≤RiccatiRows.EarlyFallback.envelope (fallback j) := by
  let hv:=(rawField hSpec square t (clock*y)).center
  have hreal:=centerPoly_eval_of_check hSpec square t (clock*y) (by decide) (by decide) square_zero
  have num:=coeff.potential (vProfile t y) (wProfile t y) ((hSpec.grid:ℝ)*hv) t (clock*y) 539967800621463395473314928085590750500379450167212180847358905273385405756937294156237111296 vSpec.grid wSpec.grid (by decide +kernel) (by decide +kernel) (vValue t y) (wValue t y) hreal
  rw [exact_weight] at num
  apply le_trans _ (budget j)
  apply add_le_add _ le_rfl
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<539967800621463395473314928085590750500379450167212180847358905273385405756937294156237111296)).mpr
  rw [mul_comm (earlyPotential _ _)]
  simpa [coeff] using num

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
