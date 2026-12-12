import LengthGrowth.ActualFlow.RowsApply
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! A square-integrable family of continuous linear forms defines a compact
operator on the original space, without separability or finiteness of the measure. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LengthGrowth.RotatingFront.Rows

variable {X E 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X}
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A single indicator factors through the scalar field. -/
theorem lift_indicator {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (c : E →L[𝕜] 𝕜) (v : E) :
    lift (indicatorConstLp 2 hs hμs c) v = c v • indicatorConstLp 2 hs hμs (1 : 𝕜) := by
  apply Lp.ext
  filter_upwards [lift_apply (indicatorConstLp 2 hs hμs c) v,
    Lp.coeFn_smul (c v) (indicatorConstLp 2 hs hμs (1 : 𝕜)),
    indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hμs) (c:=c),
    indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hμs) (c:=(1 : 𝕜))] with x hx hy h₁ h₂
  simp only [hx,hy,Pi.smul_apply,h₁,h₂]
  by_cases h : x ∈ s <;> simp [h]

/-- Finite sums of rank-one operators are compact. Continuity of the lift
and closedness in operator norm extend this to every square-integrable row. -/
theorem lift_compact (R : Lp (E →L[𝕜] 𝕜) 2 μ) : IsCompactOperator (lift R) := by
  refine Lp.induction (by norm_num) (fun S : Lp (E →L[𝕜] 𝕜) 2 μ =>
    IsCompactOperator (lift S)) ?_ ?_ ?_ R
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    let e := indicatorConstLp 2 hs hμs.ne (1 : 𝕜)
    have eq : ⇑(lift (indicatorConstLp 2 hs hμs.ne c)) = (fun z : 𝕜 => z • e) ∘ c :=
      funext (lift_indicator hs hμs.ne c)
    rw [eq]
    exact (isCompactOperator_of_locallyCompactSpace_dom c).continuous_comp
      (continuous_id.smul continuous_const)
  · intro f g hf hg _ h₁ h₂
    rw [lift_add]
    exact h₁.add h₂
  · have hclosed : IsClosed {T : E →L[𝕜] Lp 𝕜 2 μ | IsCompactOperator T} :=
      isClosed_setOfPred_isCompactOperator
    exact hclosed.preimage (lift_continuous (μ:=μ) (𝕜:=𝕜) (E:=E))

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.lift_compact
