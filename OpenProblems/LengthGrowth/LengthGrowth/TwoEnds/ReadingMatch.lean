import LengthGrowth.TwoEnds.SignedTaylor

/-! # Identification of the two L² constraints with the signed closure conditions -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

def actual (a : Profile) (m l : ℝ) (u : Data) (x : ℝ) :=
  joinedCut a m l x + if 0 ≤ x then re u.1 x else re u.2 (-x)

theorem readings_ae (b : 0 ≤ R) (e : f =ᵐ[endMeasure R] g) :
    readings R f = readings R g := by
  refine Prod.ext ?_ (read_position_congr b e)
  change (∫ r in (0:ℝ)..R, f r) = ∫ r in (0:ℝ)..R, g r
  rw [intervalIntegral.integral_of_le b,intervalIntegral.integral_of_le b]
  exact integral_congr_ae e

theorem actual_left (a : Profile) (u : Data) (p : 0 ≤ m) (l : ℝ) :
    readings m (back (actual a m l u)) = read m (truncated a m) (-u.2) := by
  apply readings_ae p
  have b : endMeasure m ≤ half := Measure.restrict_mono (fun _ h => h.1) le_rfl
  filter_upwards [ae_mono b half_pos,ae_mono b (Lp.coeFn_neg u.2)] with x hx k
  change _ = truncated a m x + ((-u.2) x).re
  rw [k]
  simp [back,actual,re,joinedCut,not_le.mpr hx]
  ring

theorem actual_right (a : Profile) (u : Data) (m : ℝ) (p : 0 ≤ l) :
    readings l (actual a m l u) = read l (truncated a l) u.1 := by
  apply readings_congr p
  intro x hx
  simp [actual,joinedCut,hx.1]

theorem signed_identity (a : Profile) (n : ℤ) (hm : 0 ≤ m) (hl : 0 ≤ l) (u : Data) :
    constraints a n m l u = -deficit n m l (actual a m l u) := by
  rw [constraints,← actual_right a u m hl,← actual_left a u hm l,deficit,required,
    bend_back,position_back,align_apply,readings,readings]
  ext <;> simp
  ring

theorem closed_iff (a : Profile) (n : ℤ) (hm : 0 ≤ m) (hl : 0 ≤ l) (u : Data) :
    constraints a n m l u = 0 ↔ Matched n m l (actual a m l u) := by
  rw [signed_identity a n hm hl,neg_eq_zero,exact_iff]

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.signed_identity
#print axioms LengthGrowth.TwoEnds.Closing.closed_iff
