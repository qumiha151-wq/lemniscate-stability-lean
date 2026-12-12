import LengthGrowth.ActualFlow.PassSystem
import LengthGrowth.ActualFlow.PassEnergy
import LengthGrowth.ActualFlow.PassPosition

/-! A global, closed weak system on (0,1), stated without any
reference to the underlying response construction. The initial
compatibility condition is part of the same existence assertion. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

structure UnitFlow (R ω : ℝ) (l : ℝ → ℝ)
    (W : ℝ → Fin 5 → ℝ → ℝ) (Q : ℝ → ℝ → ℝ) : Prop where
  length : Continuous l
  start : l 0 = R
  lower : ∀ t, 1 ≤ l t
  law : ∀ t, 0 < t → HasDerivAt l (-fixedDrift (l t) (W t) 1) t
  weak : ReadSolution 1 0 W Q
  pde : ∀ᵐ t ∂half, Q t =ᵐ[endMeasure 1] fixedRhs (l t) (W t)
  space : ∀ (i : Fin 5) (T : ℝ), 0 < T →
    IntegrableOn (fun t => (endNorm 1 (W t i))^2) (Ioc (0:ℝ) T)
  time : ∀ T : ℝ, 0 < T → IntegrableOn (fun t => (endNorm 1 (Q t))^2) (Ioc (0:ℝ) T)
  position : (∫ z in (0:ℝ)..1, Real.cos (R * ∫ y in z..1, W 0 0 y)) = 0
  intercept : ∃ c : ℝ, Tendsto (fun t => l t - ω*t) atTop (𝓝 c)
  asymptotic : ∀ δ : ℝ,
    Tendsto (fun t : ℝ => (4*(δ + 2*t)^((1:ℝ)/4)*l (Real.log (δ + 2*t)/2)) /
      (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 (2 * (2:ℝ)^((1:ℝ)/4) * ω))

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

theorem ReadFamily.unit_flow (S : ReadFamily a R D η K M N J ρ F T)
    (ha : Matching.Front a) {g : Forcing} (hg : S.solves (1/R) g) :
    UnitFlow R a.w (actualQuarter a R (S.offset g)) (S.unitJet g) (S.unitDot g) := by
  have hb := hg.2.2.1
  have he := (S.law hb).actual S.domain.ready (S.data hb)
  refine ⟨S.quarter_cont hb,he.1,S.quarter_one hb,S.unitLength hb,S.unitRead ha hb,
    S.unitEquation ha hg,S.unitJet_local hb,S.unitDot_local hb,?_,
    ⟨_,he.2.2.2.2⟩,S.model_limit hb⟩
  apply pass_position_ae S.domain.long (S.initial hb).2.2.2.1
  exact Eventually.of_forall (fun y => by
    rw [ReadFamily.unitJet,passJet_zero,(S.law hb).start,add_zero,
      show lengthAt R a.w 0 = R by simp [lengthAt]]
    rfl)

theorem unit_flow_exists :
    ∃ ω : ℝ, 0 < ω ∧ ω < 1/8 ∧ ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧
      ∃ (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (Q : ℝ → ℝ → ℝ), UnitFlow R ω l W Q := by
  obtain ⟨a,ha,hw,hu,_,_,_,h⟩ := bell_solution
  obtain ⟨D,η,K,M,N,J,ρ,F,T,_,_,_,_,_,_,_,_,_,_,_,_,hh⟩ := h 1 zero_lt_one
  refine ⟨a.w,hw,hu,?_⟩
  filter_upwards [hh] with R hR
  obtain ⟨hr,S,g,hg,_⟩ := hR
  exact ⟨hr,_,_,_,S.unit_flow ha hg.1⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.unit_flow_exists
