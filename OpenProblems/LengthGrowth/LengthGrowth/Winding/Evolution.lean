import LengthGrowth.Winding.Parameters
import LengthGrowth.Winding.Uniform
import LengthGrowth.ActualFlow.PassOutcome

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open MeasureTheory

variable {a : Profile} {C R B η : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}

/-- A solution of the rescaled PDE with its uniform curvature estimate. -/
structure Evolution (a : Profile) (C R B η : ℝ) (l : ℝ → ℝ)
    (W : ℝ → Fin 5 → ℝ → ℝ) (Q : ℝ → ℝ → ℝ) : Prop where
  initial : Matching.Front a
  profile_end : RoundEnd a.k (body a) C
  positive : 0 < a.w
  rate : 0 < η
  flow : UnitFlow R a.w l W Q
  bound : ∀ t, 0 ≤ t → ∀ z ∈ Icc (0:ℝ) 1,
    |W t 0 z - a.k (l t*z)| ≤ B*Real.exp (-η*t)

theorem evolution_exists :
    ∃ (a : Profile) (C R B η : ℝ) (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (Q : ℝ → ℝ → ℝ),
      Evolution a C R B η l W Q := by
  obtain ⟨a,ha,hw,_,_,_,_,h⟩ := bell_solution
  obtain ⟨C,hC⟩ := round_end ha
  obtain ⟨D,η,K,M,N,J,ρ,F,T,hη,_,he,_,_,_,_,_,_,_,_,_,hh⟩ := h 1 zero_lt_one
  obtain ⟨R,hR,S,g,hg,_⟩ := hh.exists
  refine ⟨a,C,R,C+S.amount g,η,_,_,_,ha,hC,hw,hη,S.unit_flow ha hg.1,?_⟩
  intro t ht z hz
  rw [ReadFamily.unitJet,passJet_zero]
  exact read_gap hC hw (by linarith only [he,hw]) hR S hg.1.2.2.1 ht hz

theorem Evolution.limits (h : Evolution a C R B η l W Q) :
    Tendsto l atTop atTop ∧
    Tendsto (fun t => l t * (B*Real.exp (-η*t))) atTop (𝓝 0) ∧
    Tendsto (fun t => l t^2 * (B*Real.exp (-η*t))) atTop (𝓝 0) := by
  obtain ⟨_,hi⟩ := h.flow.intercept
  exact ⟨length_top h.positive hi,error_decay h.rate hi B⟩

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.evolution_exists
#print axioms LengthGrowth.Winding.Evolution.limits
