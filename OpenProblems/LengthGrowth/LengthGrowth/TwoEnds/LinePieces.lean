import LengthGrowth.TwoEnds.Transmission

/-! # An L2 field on the whole line recovered from its outward half-line coordinates -/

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

theorem off_center : ∀ᵐ s : ℝ, s ≠ 0 := by
  rw [ae_iff]
  simp

theorem both_sides {P : ℝ → Prop} (p : ∀ᵐ s ∂half, P s) (n : ∀ᵐ s ∂half, P (-s)) :
    ∀ᵐ s, P s := by
  have r := (ae_restrict_iff' measurableSet_Ioi).mp p
  have l := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioi).mp n)
  filter_upwards [off_center,r,l] with s h hr hl
  rcases lt_or_gt_of_ne h with k|k
  · simpa using hl (mem_Ioi.mpr (neg_pos.mpr k))
  · exact hr k

def lineField (x y : Jet) (i : Fin 5) (s : ℝ) : ℂ :=
  (Ioi 0).indicator ⇑(x i) s + (-1:ℂ)^i.val * (Ioi 0).indicator ⇑(y i) (-s)

theorem lineField_pos (x y : Jet) (i : Fin 5) {s : ℝ} (h : 0 < s) :
    lineField x y i s = x i s := by
  simp [lineField,indicator_of_mem (mem_Ioi.mpr h),
    indicator_of_notMem (show -s ∉ Ioi 0 by simp; linarith)]

theorem lineField_neg (x y : Jet) (i : Fin 5) {s : ℝ} (h : 0 < s) :
    lineField x y i (-s) = (-1:ℂ)^i.val * y i s := by
  simp [lineField,indicator_of_mem (mem_Ioi.mpr h),
    indicator_of_notMem (show -s ∉ Ioi 0 by simp; linarith)]

theorem lineField_l2 (x y : Jet) (i : Fin 5) : MemLp (lineField x y i) 2 volume := by
  have m (f : H) : MemLp ((Ioi 0).indicator ⇑f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi).mpr (Lp.memLp f)
  have n := (m (y i)).comp_measurePreserving (Measure.measurePreserving_neg volume)
  exact (m (x i)).add (n.const_smul ((-1:ℂ)^i.val))

theorem lineField_integrable (x y : Jet) (i : Fin 5) (s t : ℝ) :
    IntervalIntegrable (lineField x y i) volume s t :=
  (((lineField_l2 x y i).locallyIntegrable (by norm_num)).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

theorem lineField_forward (x y : Jet) (i : Fin 5) {s : ℝ} (h : 0 ≤ s) :
    (∫ r in (0:ℝ)..s, lineField x y i r) = ∫ r in (0:ℝ)..s, x i r := by
  apply intervalIntegral.integral_congr_ae
  exact ae_of_all _ fun r hr => lineField_pos _ _ _ (show r ∈ Ioc 0 s from
    (uIoc_of_le h) ▸ hr).1

theorem lineField_backward (x y : Jet) (i : Fin 5) {s : ℝ} (h : 0 ≤ s) :
    (∫ r in (0:ℝ)..-s, lineField x y i r) =
      -((-1:ℂ)^i.val * ∫ r in (0:ℝ)..s, y i r) := by
  rw [intervalIntegral.integral_symm]
  have e := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := s) (lineField x y i)
  rw [neg_zero] at e
  rw [← e,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr_ae
  exact ae_of_all _ fun r hr => lineField_neg _ _ _ (show r ∈ Ioc 0 s from
    (uIoc_of_le h) ▸ hr).1

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.both_sides
#print axioms LengthGrowth.TwoEnds.lineField_l2
#print axioms LengthGrowth.TwoEnds.lineField_forward
#print axioms LengthGrowth.TwoEnds.lineField_backward
