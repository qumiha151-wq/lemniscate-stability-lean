import LengthGrowth.TwoEnds.WeightedVelocity

/-! # The endpoint speed on the actual spaces of weighted fields -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {Y : Fields} {f : ℝ → LowJet}

abbrev Speed := Lp ℝ 2 half
abbrev Speeds := Speed × Speed

def realPart : Lp ℂ 2 half →L[ℝ] Speed := Complex.reCLM.compLpL 2 half

def speed (a : Profile) (l η t : ℝ) (d : LowJet) : ℝ :=
  fade η t * (gamma a (lengthAt l a.w t) d).re

structure SpeedMap (a : Profile) (l η B : ℝ) where
  T : Fields →L[ℝ] Speed
  bound : ‖T‖ ≤ B * sqrt l
  formula : ∀ Y, ⇑(T Y) =ᵐ[half] fun t => speed a l η t (lowField Y.1 t)
  continuous : Continuous (fun p : ℝ × LowJet => speed a l η p.1 p.2)

theorem WeightedGamma.toSpeed (V : WeightedGamma a l η B) (b : 0 ≤ B) :
    Nonempty (SpeedMap a l η (‖realPart‖ * B * ‖collect‖)) := by
  obtain ⟨T,c,e⟩ := family V.T V.path (by positivity : 0 ≤ B * sqrt l) V.bound
  refine ⟨realPart.comp ((T.comp collect).restrictScalars ℝ),?_,?_,?_⟩
  · refine (realPart.opNorm_comp_le _).trans ?_
    rw [ContinuousLinearMap.norm_restrictScalars]
    refine (mul_le_mul_of_nonneg_left ((T.opNorm_comp_le collect).trans
      (mul_le_mul_of_nonneg_right c (norm_nonneg _))) (norm_nonneg realPart)).trans_eq ?_
    ring
  · intro Y
    filter_upwards [Complex.reCLM.coeFn_compLp (T (collect Y)),e (collect Y),collect_ae Y]
      with t p q r
    change realPart (T (collect Y)) t = _
    change realPart (T (collect Y)) t = (T (collect Y) t).re at p
    rw [p,q,r,V.formula,Complex.re_ofReal_mul]
    rfl
  have h := Complex.continuous_re.comp (Join.continuous_apply V.T V.path V.bound)
  exact h.congr fun p => by
    dsimp only [Function.comp_apply]
    rw [V.formula,Complex.re_ofReal_mul]
    rfl

theorem speed_maps (h : Matching.Front a) (k : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l, 1 ≤ l → Nonempty (SpeedMap a l η B) := by
  obtain ⟨B,b,q⟩ := weighted_gamma h k
  refine ⟨‖realPart‖*B*‖collect‖,by positivity,fun l hl => ?_⟩
  obtain ⟨V⟩ := q l hl
  exact V.toSpeed b

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.WeightedGamma.toSpeed
#print axioms LengthGrowth.TwoEnds.Motion.speed_maps
