import LengthGrowth.TwoEnds.BulkIntegral

/-! # Identifying the half-line kernel with the primitive on its exact interval -/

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

theorem triangle_formula (a : Profile) (d : LowJet) (hs : 0 ≤ s) :
    volterraPart a (d 0) s =
      (-2:ℂ) * ((slope (sample a.k s) : ℂ) * primitivePart a.k d s) := by
  have e : (fun r => (integralKernel a.k (s,r) : ℂ) * d 0 r) =
      (Ioo 0 s).indicator (fun r =>
        (-2:ℂ) * ((slope (sample a.k s) : ℂ) * ((bulk (sample a.k r) : ℂ) * d 0 r))) := by
    funext r
    by_cases hr : r ∈ Ioo 0 s
    · rw [indicator_of_mem hr,integralKernel,triangle,indicator_of_mem (show (s,r) ∈ wedge from hr)]
      simp only [slope,bulk,(sample_entries a.k s).2.1,(sample_entries a.k r).2.2.1,
        (sample_entries a.k r).1,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,mul_assoc]
    · rw [indicator_of_notMem hr,integralKernel,triangle,
        indicator_of_notMem (show (s,r) ∉ wedge from hr),Complex.ofReal_zero,zero_mul]
  have he : half.restrict (Ioo 0 s) = volume.restrict (Ioc 0 s) := by
    rw [show half = volume.restrict (Ioi (0:ℝ)) by rfl,
      Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr (fun _ h => h.1),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [volterraPart,e,integral_indicator measurableSet_Ioo,he,primitivePart,intervalIntegral.integral_of_le hs,
    ← integral_const_mul,← integral_const_mul]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.triangle_formula
