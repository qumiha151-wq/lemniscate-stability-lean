import LengthGrowth.ActualFlow.RowsDomain
import LengthGrowth.ActualFlow.RowsReal

/-! Extension by zero from the positive half-line to the full time axis.
The map is a complex-linear isometry and preserves real-valued inputs. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows

private theorem on_positive {P : ℝ → Prop} (h : ∀ᵐ x ∂half, P x) :
    ∀ᵐ x ∂volume, x ∈ Ioi (0:ℝ) → P x :=
  (ae_restrict_iff' measurableSet_Ioi).mp h

section Extension
variable (E : Type) [NormedAddCommGroup E]

private def extendFn (f : Lp E 2 half) : Lp E 2 (volume : Measure ℝ) :=
  ((memLp_indicator_iff_restrict measurableSet_Ioi).mpr (Lp.memLp f)).toLp _

private theorem extendFn_ae (f : Lp E 2 half) :
    ⇑(extendFn E f) =ᵐ[volume] (Ioi (0:ℝ)).indicator ⇑f :=
  MemLp.coeFn_toLp _

variable [NormedSpace ℂ E]

def zeroExtension : Lp E 2 half →ₗᵢ[ℂ] Lp E 2 (volume : Measure ℝ) where
  toFun := extendFn E
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [extendFn_ae E (f+g), extendFn_ae E f, extendFn_ae E g,
      on_positive (Lp.coeFn_add f g), Lp.coeFn_add (extendFn E f) (extendFn E g)]
      with x h hf hg he ha
    rw [h, ha, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ Ioi (0:ℝ)
    · simp only [indicator_of_mem hx, he hx, Pi.add_apply]
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' := by
    intro c f
    apply Lp.ext
    filter_upwards [extendFn_ae E (c • f), extendFn_ae E f,
      on_positive (Lp.coeFn_smul c f), Lp.coeFn_smul c (extendFn E f)]
      with x h hf he ha
    rw [h, RingHom.id_apply, ha, Pi.smul_apply, hf]
    by_cases hx : x ∈ Ioi (0:ℝ)
    · simp only [indicator_of_mem hx, he hx, Pi.smul_apply]
    · simp only [indicator_of_notMem hx, smul_zero]
  norm_map' := by
    intro f
    change ‖extendFn E f‖ = ‖f‖
    rw [Lp.norm_def, eLpNorm_congr_ae (extendFn_ae E f),
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi]
    rfl

theorem zero_extension :
    ∃ Z : Lp E 2 half →L[ℂ] Lp E 2 (volume : Measure ℝ),
      ‖Z‖ ≤ 1 ∧ ∀ f, ⇑(Z f) =ᵐ[volume] (Ioi (0:ℝ)).indicator ⇑f := by
  refine ⟨(zeroExtension E).toContinuousLinearMap, ?_, extendFn_ae E⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact ((zeroExtension E).norm_map f).le

end Extension

theorem extend_real (f : Lp H 2 half) (g : Lp H 2 (volume : Measure ℝ))
    (hf : ∀ᵐ t ∂half, realH (f t) = f t)
    (hg : ⇑g =ᵐ[volume] (Ioi (0:ℝ)).indicator ⇑f) :
    ∀ᵐ t ∂volume, realH (g t) = g t := by
  filter_upwards [on_positive hf, hg] with t ht he
  rw [he]
  by_cases hp : t ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hp, ht hp]
  · rw [indicator_of_notMem hp, map_zero]

#print axioms zeroExtension
#print axioms zero_extension
#print axioms extend_real

end LengthGrowth.RotatingFront.Rows
