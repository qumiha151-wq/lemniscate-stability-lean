import SolitonClassification.Limits.CircularFrame
import SolitonClassification.Limits.SupportMinimum
import SolitonClassification.Limits.TurnReturn

/-! # The limiting rotation factor for every bounded support return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Ellipse.return_spin {Y W : ℝ → ℂ} (e : Ellipse Y W)
    {σ L : ℝ} (i : σ=1 ∨ σ= -1)
    (b : ∀ x, axis W x≠ -(spin (σ*angleFrom W 0 x)*axis W 0))
    (s : ‖W 0‖=1) (t : ‖W L‖=1)
    (h : ratio Y=1 ∨ ∃ q : ℕ, 1≤q ∧ angleFrom W 0 L=q*π) :
    W L/W 0=spin (σ*angleFrom W 0 L) := by
  have a : companion W L=spin (σ*angleFrom W 0 L)*companion W 0 := by
    rw [(e.2.2.2.2.2.2 L).2.2,spin_sign i]
    rcases h with h|⟨q,_,h⟩
    · rw [e.circle_frame h i b];push_cast;ring
    rw [h,sin_nat_mul_pi];simp [mul_comm]
  have k (x : ℝ) (m : ‖W x‖=1) : companion W x=(D:ℂ)*W x := by
    rw [companion_axis (by rw [m];norm_num),radius,axis,m]
    simp [D]
  rw [k L t,k 0 s] at a
  apply (div_eq_iff (norm_ne_zero_iff.mp (s.trans_ne one_ne_zero))).mpr
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr D_pos.ne')
  rw [a];ring

theorem Profile.turn_factor (p : Profile) {u : ℝ} (h : p.SupportLap u)
    (v : ∀ x, 0<p.slow.w x) : spin (p.totalTurn u)=p.multiplier u := by
  have r := (p.returns h).wp 0
  rw [zero_add] at r
  have t := p.direction_sub (v 0) (v u)
  have k := p.heading_step h 0
  rw [zero_add] at k
  rw [k,add_sub_cancel_left] at t
  apply mul_right_cancel₀ (norm_ne_zero_iff.mp ((p.slow.e_unit (v 0)).trans_ne one_ne_zero))
  rw [←t,Motion.e,Motion.e,r,show p.slow.w u=p.slow.w 0 by simpa using p.w_period h 0]
  ring

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.return_spin
#print axioms ClosedSimilarity.Limits.Profile.turn_factor
