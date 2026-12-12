import LengthGrowth.ActualFlow.RowsSpectrum
import LengthGrowth.ActualFlow.RowsMiddle
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

set_option maxHeartbeats 900000

/-- A single analytic inverse family with uniform estimates on a whole vertical line. -/
def GoodLine (A : D →L[ℂ] H) (η : ℝ) : Prop :=
  ∃ (S : ℂ → H →L[ℂ] D) (C : ℝ), 0 < C ∧
    ∀ z : ℂ, z.re = -η → AnalyticAt ℂ S z ∧ Inverts (pencil A z) (S z) ∧ Bounds z (S z) C

theorem line_estimate {K : D →L[ℂ] H} (hK : IsCompactOperator K) (hk : OrderTwo K)
    {w : ℝ} (hw : |w| ≤ 1/8) {η : ℝ} (hη : η < 1/8)
    (ha : ∀ z ∈ exceptional (farL w + K), z.re ≠ -η) : GoodLine (farL w + K) η := by
  obtain ⟨S,hs⟩ := regular_family hK hw
  obtain ⟨r,_,he⟩ := high_frequency hk hw
  have h (z : ℂ) (hz : z.re = -η) :
      AnalyticAt ℂ S z ∧ Inverts (pencil (farL w + K) z) (S z) :=
    hs z (by linarith) (fun h => ha z h hz)
  let s := Metric.closedBall (0:ℂ) r ∩ {z : ℂ | z.re = -η}
  have hc : IsCompact s := (isCompact_closedBall _ _).inter_right
    (isClosed_eq Complex.continuous_re continuous_const)
  have ht : ContinuousOn S s := fun z hz => (h z hz.2).1.continuousAt.continuousWithinAt
  obtain ⟨C,_,hb⟩ := middle_bound hc ht
  refine ⟨S,max 600 C,lt_of_lt_of_le (by norm_num) (le_max_left _ _),fun z hz =>
    ⟨(h z hz).1,(h z hz).2,?_⟩⟩
  rcases le_total ‖z‖ r with hl|hl
  · exact (hb z ⟨by simpa using hl,hz⟩).mono (le_max_right _ _)
  · obtain ⟨R,hR,hb'⟩ := he z (by linarith) hl
    rw [inverse_unique (h z hz).2 hR]
    exact hb'.mono (le_max_left _ _)

theorem good_lines {K : D →L[ℂ] H} (hK : IsCompactOperator K) (hk : OrderTwo K)
    {w : ℝ} (hw : |w| ≤ 1/8) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧ GoodLine (farL w + K) η := by
  obtain ⟨η,hp,hl,hu,ha⟩ := avoid (finite_exceptional hK hk hw) he
  exact ⟨η,hp,hl,hu,line_estimate hK hk hw hu ha⟩

open Matching Quarter

/-- The profile, drift, compact correction, exceptional set and all admissible
small-shift choices belong to the same stationary solution. -/
theorem exists_resolvent_lines :
    ∃ (a : Profile) (K : D →L[ℂ] H), Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧ Realization a K ∧
      (exceptional (farL a.w + K)).Finite ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧ GoodLine (farL a.w + K) η := by
  obtain ⟨a,K,h,lo,hi,eq,e₀,e₂,hK⟩ := exists_compact_perturbation
  have hw : |a.w| ≤ 1/8 := by rw [abs_of_pos lo]; exact hi.le
  exact ⟨a,K,h,lo,hi,eq,e₀,e₂,hK,finite_exceptional hK.compact hK.bound hw,
    fun _ he => good_lines hK.compact hK.bound hw he⟩

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.exists_resolvent_lines
