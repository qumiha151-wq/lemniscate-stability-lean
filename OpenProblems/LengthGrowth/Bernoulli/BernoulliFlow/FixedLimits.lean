import BernoulliFlow.ExponentialTail

/-! # Curvature and tangent converge without extraction -/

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

theorem TailSmall.uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → ℝ → E} (a : TailSmall f) : ∃ g,TendstoUniformly f g atTop := by
  have ex (x : ℝ) : ∃ y,Tendsto (fun t => f t x) atTop (𝓝 y) := by
    apply cauchy_map_iff_exists_tendsto.mp
    apply Metric.cauchySeq_iff.mpr
    intro ε ep
    obtain ⟨T,u⟩ := a ε ep
    exact ⟨T,fun t i v j => u t i v j x⟩
  choose g lim using ex
  refine ⟨g,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε ep
  obtain ⟨T,u⟩ := a (ε/2) (half_pos ep)
  filter_upwards [eventually_ge_atTop T] with t ht
  intro x
  refine lt_of_le_of_lt ?_ (half_lt_self ep)
  apply le_of_tendsto ((lim x).dist (tendsto_const_nhds (x:=f t x)))
  exact eventually_atTop.mpr ⟨T,fun v hv => (u v hv t ht x).le⟩

namespace Inside
variable (a : Inside c s)
include a

theorem bend_limit : ∃ k,TendstoUniformly (bend c) k atTop := by
  apply TailSmall.uniform
  apply tails (d:=fun t x => clockRate c t*spinD c t (x+offset c t)) a a.spinD_small
    (fun _ ht => bend_time c a.flow ht)
  intro t x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (clock_pos c t)]

theorem dir_limit : ∃ T,TendstoUniformly (dir c) T atTop := by
  apply TailSmall.uniform
  apply tails (d:=fun t x => (clockRate c t*spin c t (x+offset c t)) • (Complex.I*dir c t x))
    a a.spin_small (fun _ ht => dir_time c a.flow ht)
  intro t x
  rw [norm_smul,Real.norm_eq_abs,normal_size,mul_one,abs_mul,abs_of_pos (clock_pos c t)]
end Inside
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.bend_limit
#print axioms BernoulliFlow.Evolution.Inside.dir_limit
