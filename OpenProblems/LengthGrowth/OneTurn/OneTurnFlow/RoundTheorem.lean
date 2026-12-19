import OneTurnFlow.FixedCircle

/-! # The smooth round limit and the exact physical length coefficient -/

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

theorem round_from_oscillation (lim : Tendsto c.multicoverOscillation atTop (𝓝 0)) :
    FixedCircleLimit c ∧
    Tendsto (fun t => c.length t/t^((1:ℝ)/4)) atTop
      (𝓝 ((2:ℝ)^((1:ℝ)/4)*c.initialAbsoluteTurning)) := by
  have f := winding_floor c lim
  have sn : turn c≠0 := abs_pos.mp ((by norm_num : (0:ℝ)<6).trans_le f)
  exact ⟨fixed_circle c hf sn (smooth_of_excess c hf lim),
    ratio c _ (abs_nonneg _) (c.sharp_length_of_oscillation_limit hf f lim)⟩

/-- Both orientations, arbitrary nonzero multiplicity. The hypothesis
is needed at one time only. The wider low-energy bound may also be used. -/
theorem round_limit {s : ℝ} (hs : 0≤s) (nonzero : turn c≠0)
    (entry : 2*c.normalizedProduct s ≤ 16*π^2 ∨
      ∃ n : ℝ,1≤n^2 ∧ turn c=2*π*n ∧
        2*c.normalizedProduct s ≤ (2*π*n)^2+NashConstants.allowance n) :
    FixedCircleLimit c ∧
    Tendsto (fun t => c.length t/t^((1:ℝ)/4)) atTop
      (𝓝 ((2:ℝ)^((1:ℝ)/4)*|turn c|)) := by
  apply round_from_oscillation c hf
  rcases entry with cap|⟨n,hn,tr,small⟩
  · have h := (sharp c hf nonzero hs cap).2.2.2.1.sub_const (c.initialAbsoluteTurning^2)
    rw [sub_self] at h
    exact h
  exact nash_slice c hf hn tr hs small

end OneTurnFlow

#print axioms OneTurnFlow.round_limit
#print axioms OneTurnFlow.round_from_oscillation
