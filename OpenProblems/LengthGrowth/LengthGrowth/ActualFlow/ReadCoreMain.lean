import LengthGrowth.ActualFlow.ReadCore

/-! Existence of an actual family of trial responses. All conclusions
except the last implication hold before solving the remaining equation. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

open FreeElasticScalar

theorem read_core :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ D η K M N J ρ F T : ℝ, 0 < η ∧ η < ε ∧ η < a.w/256 ∧
        η < 1/8 ∧ 0 < D ∧ 0 < K ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 ≤ J ∧ 0 < ρ ∧ 0 < F ∧ 0 < T ∧
        ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ ∃ S : ReadFamily a R D η K M N J ρ F T,
          readSmall R a.w η S.gap ∧ readSmall R a.w η S.transport ∧
          (∀ g : Forcing, ‖g‖ ≤ 1/R →
            ReadSolution R a.w (S.init.P.pathJet g) (S.q g) ∧
            position R (truncated a R + S.u g 0) = 0 ∧
            Nonempty (InitialLoop R (truncated a R + S.u g 0)) ∧
            LengthLaw a R (S.u g) (S.offset g) ∧
            (∀ t, 0 < t → HasDerivAt (S.offset g) (S.speed g t) t) ∧
            Tendsto (fun t => predictedLength a R (S.u g) t / fourthRoot t -
              2*a.w*fourthRoot 2*Real.log t) atTop
                (𝓝 (lengthIntercept a.w (lengthConstant a R (S.u g))))) ∧
          (sourceBudget R a.w η (S.rest 0) ((1/R)/4) →
           (∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R →
             sourceBudget R a.w η (S.rest g - S.rest j) (‖g-j‖/4)) →
           ∃! g : Forcing, S.solves (1/R) g) := by
  obtain ⟨a,ha,hw,hu,he,h₀,h₂,hi⟩ := read_family
  refine ⟨a,ha,hw,hu,he,h₀,h₂,fun ε hε => ?_⟩
  obtain ⟨D,η,K,M,N,J,ρ,F,T,hη,hs,hp,hq,hD,hK,hM,hN,hJ,hρ,hF,hT,_,ht⟩ := hi ε hε
  refine ⟨D,η,K,M,N,J,ρ,F,T,hη,hs,hp,hq,hD,hK,hM,hN,hJ,hρ,hF,hT,?_⟩
  filter_upwards [ht,ReadFamily.small_ball ha hw hD η K M N J ρ F T zero_lt_one,
    ReadFamily.gap_small ha hw hD η K M N J ρ F T,
    ReadFamily.transport_small ha hw hD hη K M N J ρ F T] with R hR hr hg hk
  obtain ⟨hL,⟨S⟩⟩ := hR
  refine ⟨hL,S,hg S,hk S,?_,S.rest_criterion ha (hr S).1 (hg S) (hk S)⟩
  intro g hb
  have hf := ReadFamily.fits (hr S).1 hb
  have hI := S.initial hf
  exact ⟨S.spatial g,hI.2.2.2.1,hI.2.2.2.2,S.law hf,fun _ h => S.derivative hf h,
    (S.path hf).two_terms S.domain.ready hη (S.nonneg g) (S.enters hf)⟩


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.read_core
