import LengthGrowth.TwoEnds.IntegralCoefficients

/-! # The triangular integral on complex data and subtraction of its primitive factors -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

variable {F : (Fin 4 → ℝ) → ℝ}

variable {u : ℝ → ℝ}

def primitivePart (u : ℝ → ℝ) (d : LowJet) (x : ℝ) :=
  ∫ r in (0:ℝ)..x, (bulk (sample u r) : ℂ) * d 0 r

theorem bulk_sub (h : Matching.Front a) (hA : 1 ≤ A) (d : LowJet) (hs : 0 ≤ s) :
    accumulate (difference a bulk) A d s =
      primitivePart (truncated a A) d s - primitivePart a.k d s := by
  have k : Continuous bulk := by unfold bulk; fun_prop
  have r : Continuous (fun x => bulk (sample (truncated a A) x)) :=
    k.comp ((sample_cont a (L := fun _ => A) continuous_const (fun _ => hA)).comp
      ((continuous_const (y := (0:ℝ))).prodMk continuous_id))
  have z := (interval_L2 (Lp.memLp (d 0)) le_rfl hs).1
  have sub := intervalIntegral.integral_sub
    (z.continuousOn_mul (Complex.continuous_ofReal.comp r).continuousOn)
    (z.continuousOn_mul (Complex.continuous_ofReal.comp (full_cont h k)).continuousOn)
  simp only [Function.comp_apply,full] at sub
  rw [primitivePart,primitivePart,← sub]
  simp only [accumulate,difference,coeff,full,Complex.ofReal_sub,sub_mul]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.bulk_sub
