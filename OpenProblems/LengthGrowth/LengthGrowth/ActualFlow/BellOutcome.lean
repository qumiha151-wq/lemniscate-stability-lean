import LengthGrowth.ActualFlow.BellRest
import LengthGrowth.ActualFlow.ReadOutcome

/-! An unconditional weak response on the entire positive time axis.
Uniqueness refers to the load in the chosen ball. The limit concerns
the scalar length model. Smooth geometric realization is separate. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

open FreeElasticScalar

theorem bell_solution :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ D η K M N J ρ F T : ℝ, 0 < η ∧ η < ε ∧ η < a.w/256 ∧
        η < 1/8 ∧ 0 < D ∧ 0 < K ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 ≤ J ∧ 0 < ρ ∧ 0 < F ∧ 0 < T ∧
        ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ ∃ S : ReadFamily a R D η K M N J ρ F T,
          ∃! g : Forcing, S.solves (1/R) g ∧
            (∀ t, 0 < t → HasDerivAt (actualQuarter a R (S.offset g))
              (-driftEnd a (lengthAt R a.w t) (S.offset g t) (S.u g t)) t) ∧
            (∀ T' : ℝ, 0 < T' → IntegrableOn
              (fun t => (endNorm (lengthAt R a.w t) (S.q g t))^2) (Ioc (0:ℝ) T')) ∧
            (∀ i : Fin 5, Integrable (fun t => (Real.exp (η*t) *
              endNorm (lengthAt R a.w t) (S.init.P.pathJet g t i))^2) half) ∧
            ∀ δ : ℝ, Tendsto (fun t : ℝ => S.model g δ t / (t^((1:ℝ)/4) * Real.log t)) atTop
              (𝓝 (2 * (2:ℝ)^((1:ℝ)/4) * a.w)) := by
  obtain ⟨a,ha,hw,hu,he,h₀,h₂,hi⟩ := read_family
  refine ⟨a,ha,hw,hu,he,h₀,h₂,fun ε hε => ?_⟩
  obtain ⟨D,η,K,M,N,J,ρ,F,T,hη,hs,hp,hq,hD,hK,hM,hN,hJ,hρ,hF,hT,_,ht⟩ := hi ε hε
  refine ⟨D,η,K,M,N,J,ρ,F,T,hη,hs,hp,hq,hD,hK,hM,hN,hJ,hρ,hF,hT,?_⟩
  obtain ⟨G,hG,hb⟩ := ReadFamily.rest_uniform ha hw hD hη hp.le K M N J ρ F T
  filter_upwards [ht,hb,ReadFamily.weak_outcome ha hw hD hη K M N J ρ F T hG]
    with R hR hr ho
  obtain ⟨hL,⟨S⟩⟩ := hR
  exact ⟨hL,S,ho S (hr S)⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.bell_solution
