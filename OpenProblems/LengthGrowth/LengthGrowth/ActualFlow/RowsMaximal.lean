import LengthGrowth.ActualFlow.RowsFourier
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

open Matching Quarter

/-- A real-linear, weighted right inverse on positive time. -/
theorem time_inverse {A : D →L[ℂ] H} {η : ℝ} (h : GoodLine A η) (ha : PreservesReal A) :
    TimeInverse A η := by
  obtain ⟨T,ht⟩ := shifted_solver h
  exact real_half_solver ha T ht

theorem front_inverse {a : Profile} {K : D →L[ℂ] H} (h : Matching.Front a)
    (hk : Realization a K) (hw : |a.w| ≤ 1/8) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
      GoodLine (farL a.w + K) η ∧ TimeInverse (farL a.w + K) η := by
  obtain ⟨η,hp,hu,hb,hl⟩ := good_lines hk.compact hk.bound hw he
  exact ⟨η,hp,hu,hb,hl,time_inverse hl (real_linearization h hk)⟩

/-- No inverse, spectral, profile, or input data hypotheses. The boundary conditions
are part of the graph domain, and no temporal initial value is prescribed. -/
theorem exists_weighted_inverse :
    ∃ (a : Profile) (K : D →L[ℂ] H), Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧ Realization a K ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        GoodLine (farL a.w + K) η ∧ TimeInverse (farL a.w + K) η := by
  obtain ⟨a,K,h,lo,hi,eq,e₀,e₂,hK⟩ := exists_compact_perturbation
  have hw : |a.w| ≤ 1/8 := by rw [abs_of_pos lo]; exact hi.le
  exact ⟨a,K,h,lo,hi,eq,e₀,e₂,hK,fun _ he => front_inverse h hK hw he⟩

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.exists_weighted_inverse
