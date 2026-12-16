import SolitonClassification.MomentFields
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

abbrev I := Icc (-2:ℝ) 2
abbrev H := C(I,ℝ)
abbrev B := Label → ℝ
abbrev E := Slot → ℝ
abbrev P := Slot → H
abbrev Data := B × E × ℝ

def clip : ℝ → I := projIcc (-2) 2 (by norm_num)
theorem clip_cont : Continuous clip := continuous_projIcc

def extendLine (f : H) (s : ℝ) := f (clip s)
theorem extendLine_cont (f : H) : Continuous (extendLine f) :=
  f.continuous.comp clip_cont

def prim (f : H) (s : ℝ) := ∫ x in (0:ℝ)..s, extendLine f x
theorem prim_rate (f : H) (s : ℝ) : HasDerivAt (prim f) (extendLine f s) s :=
  ((extendLine_cont f).integral_hasStrictDerivAt 0 s).hasDerivAt

def primitive : H →ₗ[ℝ] H where
  toFun f := ⟨fun s => prim f s, (show Continuous (prim f) from
    continuous_iff_continuousAt.mpr fun s => (prim_rate f s).continuousAt).comp
      continuous_subtype_val⟩
  map_add' f g := by
    ext s
    change (∫ x in (0:ℝ)..s.val, extendLine f x+extendLine g x) =
      prim f s.val + prim g s.val
    exact intervalIntegral.integral_add ((extendLine_cont f).intervalIntegrable _ _)
      ((extendLine_cont g).intervalIntegrable _ _)
  map_smul' r f := by
    ext s
    change (∫ x in (0:ℝ)..s.val, r * extendLine f x) = r * prim f s.val
    rw [intervalIntegral.integral_const_mul]
    rfl

def J : H →L[ℝ] H := primitive.mkContinuous 2 <| by
  intro f
  apply (ContinuousMap.norm_le (primitive f) (C:=2*‖f‖) (by positivity)).mpr
  intro s
  change ‖∫ x in (0:ℝ)..s.val, extendLine f x‖ ≤ _
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=‖f‖) (fun x _ => f.norm_coe_le_norm (clip x))).trans
  rw [sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr s.property) (norm_nonneg _)

theorem J_clip (f : H) {s : ℝ} (hs : s∈I) :
    J f (clip s) = prim f s := by
  change prim f (clip s).val=_
  rw [clip,projIcc_of_mem _ hs]

theorem J_rate (f : H) {s : ℝ} (hs : s∈Ioo (-2:ℝ) 2) :
    HasDerivAt (extendLine (J f)) (extendLine f s) s := by
  apply (prim_rate f s).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact J_clip f (Ioo_subset_Icc_self ht)

theorem J_zero (f : H) : J f (clip 0)=0 := by
  rw [J_clip f (by constructor <;> norm_num),prim,intervalIntegral.integral_same]

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.J_rate
#print axioms ClosedSimilarity.ShapeMoments.Shooting.J_zero
