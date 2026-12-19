import BernoulliFlow.SmoothLimit

/-! # Two limiting shapes for the low-energy normal flow -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

def CircleOutcome (c : ForwardImmersion) : Prop :=
  |turn c|=tau ∧ FixedCircleLimit c ∧
  Tendsto (fun t => 2*c.normalizedProduct t) atTop (𝓝 (4*π^2)) ∧
  Tendsto (fun t => c.length t/t^((1:ℝ)/4)) atTop (𝓝 ((2:ℝ)^((1:ℝ)/4)*tau))

def LemniscateOutcome (c : ForwardImmersion) : Prop :=
  turn c=0 ∧ SmoothLimit c ∧
  Tendsto (fun t => 2*c.normalizedProduct t) atTop (𝓝 (36*π)) ∧
  Tendsto (fun t => c.length t/t^((1:ℝ)/4)) atTop (𝓝 ((30:ℝ)^((1:ℝ)/4)*Model.ell))

theorem Inside.outcome (a : Inside c s) : LemniscateOutcome c :=
  ⟨a.zero,a.smooth_limit,a.bending_limit,a.length_limit⟩

theorem circle_outcome (hf : c.IsNormalFEF) (hs : 0≤s) (z : turn c≠0)
    (cap : 2*c.normalizedProduct s<16*π^2) : CircleOutcome c := by
  have i := OneTurnFlow.sharp c hf z hs cap.le
  have v := pow_le_pow_left₀ (show 0≤c.initialAbsoluteTurning from abs_nonneg _)
    (c.multicover_floor hs) 2
  rw [c.rootBending_sq hs] at v
  have q : c.initialAbsoluteTurning=tau := i.1.resolve_right (by
    intro u;rw [u,tau] at v;linarith only [v,cap])
  have k := round_limit c hf hs z (Or.inl cap.le)
  have w : |turn c|=tau := q
  rw [w] at k
  have l := i.2.2.2.1
  rw [q,show tau^2=4*π^2 by unfold tau;ring] at l
  exact ⟨w,k.1,l,k.2⟩

/-- At entry one may use either the distance test for turning zero or
the absolute low-energy test without specifying the turning number. -/
theorem two_shapes (hf : c.IsNormalFEF) (hs : 0≤s)
    (cap : 2*c.normalizedProduct s≤4*π^2+74 ∨
      (turn c=0 ∧ distance c s ≤ 0.325^2)) :
    CircleOutcome c ∨ LemniscateOutcome c := by
  rcases cap with h|⟨z,h⟩
  · by_cases z : turn c=0
    · exact Or.inr (from_energy c hf z hs h).outcome
    exact Or.inl (circle_outcome hf hs z (by
      linarith only [h,pow_le_pow_left₀ (by norm_num) pi_gt_three.le 2]))
  exact Or.inr (Inside.outcome ⟨hf,z,hs,h⟩)
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.outcome
#print axioms BernoulliFlow.Evolution.circle_outcome
#print axioms BernoulliFlow.Evolution.two_shapes
