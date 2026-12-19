import BernoulliFlow.LossPairing

/-! # Contact with the minimizing squared distance in physical time -/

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

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

theorem κ_eq (t : ℝ) : κ c t=Entry.normalized (profile c t) := by
  funext x
  rw [profile_all,Entry.normalized,(slice c t).closedFrenetCurve_period,
    (slice c t).closedFrenetCurve_curvature]
  rfl

theorem angle (hf : c.IsNormalFEF) (z : turn c=0) (ht : 0≤t) :
    ClosedAngle (Physical.turn (asPlane (profile c t))) (κ c t) := by
  rw [κ_eq]
  apply Physical.closed
  rw [curvature_match,profile_eq c ht]
  exact (c.nash_closed_turn_at hf ht).trans z

theorem distance_entry (hf : c.IsNormalFEF) (z : turn c=0) (ht : 0≤t)
    (b : 2*c.normalizedProduct t≤4*π^2+74) : distance c t < 0.299^2 := by
  obtain ⟨s,h⟩ := Entry.from_flow c hf z ht b
  rw [←κ_eq] at h
  exact (dist_le c s t).trans_lt ((sq_lt_sq₀ (rn _) (by norm_num)).mpr h)

theorem shifted_jet (s t : ℝ) :
    Jet (fun x => κ c t x-K (x-s)) (fun x => κ₁ c t x-D (x-s))
      (fun x => κ₂ c t x+2/9*K (x-s)^3) := by
  refine ⟨?_,fun x => ?_,fun x => ?_,by fun_prop⟩
  · intro x;dsimp only;rw [κ_p c t,add_sub_right_comm,K_p]
  · exact (κ_d c t x).sub (translate_deriv K_d (-s) x)
  apply ((κ₁_d c t x).sub (translate_deriv D_d (-s) x)).congr_deriv
  rw [←sub_eq_add_neg];ring

theorem optimal_rate (hf : c.IsNormalFEF) (z : turn c=0) (ht : 0<t) {s : ℝ}
    (m : test c s t=distance c t) (b : distance c t ≤ 0.32504^2) :
    responseK c s t ≤ -0.029*distance c t := by
  obtain ⟨w,p,q,d,i⟩ := static_estimate (angle c hf z ht.le) (fields c t) (s:=s) m b
  rw [responseK,pairing c t (shifted_jet c s t) p q d]
  simp_rw [force_id]
  unfold distance
  linarith only [i]

theorem contact (hf : c.IsNormalFEF) (z : turn c=0) (ht : 0<t)
    (b : distance c t ≤ 0.32504^2) :
    ∃ (s d : ℝ),test c s t=distance c t ∧ HasDerivAt (test c s) d t ∧
      d ≤ -0.058*clockRate c t*distance c t := by
  obtain ⟨s,m⟩ := dist_best c t
  refine ⟨s,_,m,test_d c hf ht s,?_⟩
  linarith only [mul_le_mul_of_nonneg_left (optimal_rate c hf z ht m b) (clock_pos c t).le]
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.κ_eq
#print axioms BernoulliFlow.Evolution.distance_entry
#print axioms BernoulliFlow.Evolution.optimal_rate
#print axioms BernoulliFlow.Evolution.contact
