import LengthGrowth.ActualFlow.EdgeResponse
import LengthGrowth.ActualFlow.EdgeInverse
import LengthGrowth.ActualFlow.EdgeEvolution
import LengthGrowth.ActualFlow.EdgeReal

/-! Use a single time weight for the two different endpoint conditions.
There is no need to match two discrete exceptional sets of weights. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

open Matching Quarter

theorem flat_solver {η : ℝ} (hη : η ≤ 1/4) : Solves evenA η := by
  obtain ⟨S,hs,hb,he⟩ := even_line η hη
  obtain ⟨T,ht⟩ := evolution evenDomain even_closed evenA η S hs hb he
  exact solve evenA η realE realE_val even_real T ht

theorem center_solver {A : D →L[ℂ] H} {η : ℝ} (h : GoodLine A η)
    (ha : PreservesReal A) : Solves A η := by
  obtain ⟨T,ht⟩ := shifted_solver h
  exact solve A η realD realD_val ha T ht

theorem matched_solvers :
    ∃ (a : Profile) (K : D →L[ℂ] H), Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧ Realization a K ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        Solves (farL a.w + K) η ∧ Solves evenA η := by
  obtain ⟨a,K,h,lo,hi,eq,e₀,e₂,hK,hg⟩ := exists_weighted_inverse
  refine ⟨a,K,h,lo,hi,eq,e₀,e₂,hK,fun ε he => ?_⟩
  obtain ⟨η,hp,hu,hb,hl,_⟩ := hg ε he
  exact ⟨η,hp,hu,hb,center_solver hl (real_linearization h hK),flat_solver (by linarith)⟩

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.matched_solvers
