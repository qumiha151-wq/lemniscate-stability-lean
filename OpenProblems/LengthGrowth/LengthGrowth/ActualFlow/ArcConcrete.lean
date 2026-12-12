import LengthGrowth.ActualFlow.ArcResponse
import LengthGrowth.ActualFlow.ArcMain

/-! For the constructed front and every sufficiently long initial length,
select a Lipschitz family of exact initial corrections solving the moving
reference problem. No smallness of its operator norm is assumed. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter Corrector

theorem closed_initial :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ η K M N ρ : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        0 < K ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 < ρ ∧
        ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ |position R (truncated a R)| ≤ ρ / (2 * R) ∧
          ∃ (w v : ℝ → ℝ) (C : ℝ), Modes R M N a.w η w v ∧
            Nonempty (Response a R η C K ρ (truncated a R) w v) := by
  obtain ⟨a,ha,hω,hw,he,h₀,h₂,hi⟩ := exact_initial
  obtain ⟨D,hD,ht⟩ := truncation_bound ha
  refine ⟨a,ha,hω,hw,he,h₀,h₂,fun ε hε => ?_⟩
  obtain ⟨η,hp,hu,hη,hs⟩ := hi ε hε
  obtain ⟨r,K,M,N,ρ,hr,hK,hM,hN,hρ,hj⟩ := hs D hD
  refine ⟨η,K,M,N,ρ,hp,hu,hη,hK,hM,hN,hρ,?_⟩
  filter_upwards [eventually_ge_atTop r,base_small ha hρ] with R hR hb
  have h₁ := hr.trans hR
  obtain ⟨w,v,m,hv⟩ := hj R hR
  obtain ⟨C,_,hc⟩ := hv _ (truncated_cont a R) (truncated_flat a h₁) (ht R h₁)
  exact ⟨h₁,hb,w,v,C,m,hc.response h₁ hK hb⟩


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.closed_initial
