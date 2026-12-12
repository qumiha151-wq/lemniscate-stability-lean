import LengthGrowth.ActualFlow.NashPower
import LengthGrowth.ActualFlow.NashRestart

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology LengthGrowth.NashConstants
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

/-- Signed turning and the initial excess suffice for the uniform decay
power and the exact length coefficient, at arbitrary multiplicity. -/
theorem deficit_asymptotics (hf : c.IsNormalFEF)
    {n : ℝ} (hn : 1 ≤ n^2)
    (turn : arcTurn (c.position 0) 0 c.period = 2*Real.pi*n)
    (initial : 2*c.normalizedProduct 0 ≤ (2*Real.pi*n)^2+allowance n) :
    (∀ t, 0≤t → (2*c.normalizedProduct t-(2*Real.pi*n)^2)*
        (c.deficitTimeOffset+t)^((1:ℝ)/18000) ≤
        (2*c.normalizedProduct 0-(2*Real.pi*n)^2)*c.deficitTimeOffset^((1:ℝ)/18000)) ∧
    Tendsto (fun t => 2*c.normalizedProduct t-(2*Real.pi*n)^2) atTop (𝓝 0) ∧
    Tendsto (fun t => c.length t^4/t) atTop (𝓝 (2*(2*Real.pi*n)^4)) := by
  have tr : c.initialAbsoluteTurning=|2*Real.pi*n| := congrArg abs turn
  have c2 : c.initialAbsoluteTurning^2=(2*Real.pi*n)^2 := by rw [tr,sq_abs]
  have c4 : c.initialAbsoluteTurning^4=(2*Real.pi*n)^4 := by
    rw [show c.initialAbsoluteTurning^4=(c.initialAbsoluteTurning^2)^2 by ring,c2];ring
  have six : 6≤c.initialAbsoluteTurning := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [c2]
    have pi : 9 ≤ Real.pi^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
    linarith only [mul_le_mul pi hn (by norm_num) (sq_nonneg _)]
  have tp : 0<c.initialAbsoluteTurning := by linarith only [six]
  have cap : 2*c.normalizedProduct 0 ≤ 3*c.initialAbsoluteTurning^2 := by
    rw [c2]
    linarith only [initial,allowance_upper hn]
  have gap := c.physical_deficit_gap hf hn turn initial
  have lim:=c.deficit_oscillation_limit hf gap tp cap
  have co:=c.sharp_length_of_oscillation_limit hf six lim
  rw [c4] at co
  refine ⟨fun t ht=>?_,?_,co⟩
  · simpa only [multicoverOscillation,c2] using c.deficit_power_decay hf gap tp cap ht
  · rw [←c2]
    exact lim

/-- No restriction before the slice at time s. -/
theorem sharp_length_of_any_deficit_slice (hf : c.IsNormalFEF)
    {n : ℝ} (hn : 1 ≤ n^2)
    (turn : arcTurn (c.position 0) 0 c.period = 2*Real.pi*n)
    {s : ℝ} (hs : 0 ≤ s)
    (small : 2*c.normalizedProduct s ≤ (2*Real.pi*n)^2+allowance n) :
    Tendsto (fun t => c.length t^4/t) atTop (𝓝 (2*(2*Real.pi*n)^4)) := by
  let g := c.rescaled 1 s one_pos hs
  have init : 2*g.normalizedProduct 0 ≤ (2*Real.pi*n)^2+allowance n := by
    rw [show g.normalizedProduct 0=c.normalizedProduct s from c.offset_product hs]
    exact small
  exact c.offset_limit hs (g.deficit_asymptotics (c.rescaled_isNormalFEF hf _ _ _ _) hn
    ((c.offset_turn hf hs).trans turn) init).2.2

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.deficit_asymptotics
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.sharp_length_of_any_deficit_slice
