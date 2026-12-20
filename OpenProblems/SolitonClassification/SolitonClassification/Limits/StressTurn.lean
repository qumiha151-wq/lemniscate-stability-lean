import SolitonClassification.Limits.LiftStress

/-! # The lifted stress angle gives the tangent multiplier on every support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

def turn (p : Exponential.Circuit) (t : ℝ) := cumulative p.z.k (p.A*t)

theorem turn_eq (p : Exponential.Circuit) (u : ℝ) :
    turn p u=p.H*cumulative p.K u := by
  have d (t : ℝ) : HasDerivAt (fun t => turn p t-p.H*cumulative p.K t) 0 t := by
    have i := p.Ap
    apply (((cumulative_d (Pitch.cont p.z.dk) _).comp t (hasDerivAt_const_mul p.A)).sub
      ((cumulative_d (Pitch.cont p.dK) t).const_mul p.H)).congr_deriv
    rw [Exponential.Circuit.K,←p.A_sq,sub_eq_zero]
    field_simp
  have v := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) u 0
  simpa [turn,cumulative,sub_eq_zero] using v

theorem spin_turn {u : ℝ} (h : p.SupportLap u) : spin ((arc g).ψ u)=spin (turn p u) := by
  apply mul_right_cancel₀ (show p.slow.e 0≠0 by
    exact norm_ne_zero_iff.mp (by rw [p.slow.e_unit (g.live 0)];norm_num))
  rw [←direction,p.slow.frame (g.live u),p.slow.frame (g.live 0),turn_eq]
  have a := p.m_period h 0
  have b := p.v_period h 0
  rw [zero_add] at a b
  have t : p.slow.T 0=1 := by
    change spin (p.H*cumulative p.K 0)=1
    simp [cumulative,spin_zero]
  rw [a,b,t,mul_one,mul_comm]
  rfl

theorem spin_double {u : ℝ} (h : p.SupportLap u) {n : ℤ} (i : turn p u=n*π) :
    spin (2*(arc g).ψ u)=1 := by
  rw [two_mul,spin_add,spin_turn g h,←spin_add,i,Branch.spin_integral]
  exact ⟨n,by ring⟩

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.turn_eq
#print axioms ClosedSimilarity.Limits.Selected.Physical.spin_turn
#print axioms ClosedSimilarity.Limits.Selected.Physical.spin_double
