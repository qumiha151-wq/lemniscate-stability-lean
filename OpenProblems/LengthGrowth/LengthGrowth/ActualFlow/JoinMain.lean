import LengthGrowth.ActualFlow.JoinInside

/-! Unconditional existence of the two-chart system for the reference
linear equation on the expanding interval. The equation uses the central
compact term and a constant far-field expression. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter

variable {w η a : ℝ} {K : D →L[ℂ] H}

structure Coupled (w η a : ℝ) (K : D →L[ℂ] H)
    (c : Chart (farL w + K) η) (r : Chart evenA η) where
  left : Forcing →L[ℝ] Forcing
  right : Forcing →L[ℝ] Forcing
  left_bound : ‖left‖ ≤ 2
  right_bound : ‖right‖ ≤ 2
  law : ∀ g : Forcing, ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < lengthAt a w t →
    (interior (lengthAt a w) w K (c.P (left g)) (c.Q (left g))
      (r.P (right g)) (r.Q (right g)) t x).re = (g t x).re

theorem coupling (hw : 0 ≤ w) (hk : IsCompactOperator K)
    (c : Chart (farL w + K) η) (r : Chart evenA η) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ a : ℝ, N ≤ a → Nonempty (Coupled w η a K c r) := by
  obtain ⟨N,hN,h⟩ := large_inverse hw hk c r
  refine ⟨N,hN,fun a ha => ?_⟩
  obtain ⟨P,S,hs,he⟩ := h a ha
  refine ⟨(first P.d).comp S,(second P.R P.d).comp S,?_,?_,fun g => ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    exact fun g => (first_norm P.d (S g)).trans (S.le_of_opNorm_le hs g)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    exact fun g => (second_norm P.R P.d (S g)).trans (S.le_of_opNorm_le hs g)
  · exact inside P K _ _ _ _ g (he g)

theorem reference_system :
    ∃ (a : Profile) (K : D →L[ℂ] H), Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧ Realization a K ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        ∃ (c : Chart (farL a.w + K) η) (r : Chart evenA η) (N : ℝ),
          1 ≤ N ∧ ∀ l : ℝ, N ≤ l → Nonempty (Coupled a.w η l K c r) := by
  obtain ⟨a,K,h,lo,hi,eq,e₀,e₂,hK,hg⟩ := full_charts
  refine ⟨a,K,h,lo,hi,eq,e₀,e₂,hK,fun ε he => ?_⟩
  obtain ⟨η,hp,hu,hb,c,r,_⟩ := hg ε he
  exact ⟨η,hp,hu,hb,c,r,coupling lo.le hK.compact c r⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.reference_system
