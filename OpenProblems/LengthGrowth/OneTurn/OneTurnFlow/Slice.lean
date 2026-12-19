import OneTurnFlow.Shape

/-! # Arbitrary nonzero winding from a single low-deficit slice -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


variable (c : ForwardImmersion) (hf : c.IsNormalFEF)
include hf

theorem nash_slice {n : ℝ} (hn : 1 ≤ n^2)
    (tr : turn c=2*π*n) {s : ℝ} (hs : 0 ≤ s)
    (small : 2*c.normalizedProduct s ≤ (2*π*n)^2+NashConstants.allowance n) :
    Tendsto c.multicoverOscillation atTop (𝓝 0) := by
  let g := c.rescaled 1 s one_pos hs
  have init : 2*g.normalizedProduct 0 ≤ (2*π*n)^2+NashConstants.allowance n := by
    rw [show g.normalizedProduct 0=c.normalizedProduct s from c.offset_product hs]
    exact small
  have z := (g.deficit_asymptotics (c.rescaled_isNormalFEF hf _ _ _ _) hn
    ((c.offset_turn hf hs).trans tr) init).2.1
  have a := z.comp (tendsto_atTop_add_const_right atTop (-s) (tendsto_id (α:=ℝ)))
  have b : c.initialAbsoluteTurning=|2*π*n| := congrArg abs tr
  have j (t : ℝ) : g.normalizedProduct t=c.normalizedProduct (s+t) := shifted c hs t
  unfold multicoverOscillation
  simpa only [b,sq_abs,Function.comp_def,id_eq,j,
    show ∀ t : ℝ,s+(t+ -s)=t from fun t => by ring] using a

theorem nash_shape {n : ℝ} (hn : 1 ≤ n^2)
    (tr : turn c=2*π*n) {s : ℝ} (hs : 0 ≤ s)
    (small : 2*c.normalizedProduct s ≤ (2*π*n)^2+NashConstants.allowance n) :
    RoundLimit c :=
  round_of_excess c hf (nash_slice c hf hn tr hs small)

end OneTurnFlow

#print axioms OneTurnFlow.nash_shape
