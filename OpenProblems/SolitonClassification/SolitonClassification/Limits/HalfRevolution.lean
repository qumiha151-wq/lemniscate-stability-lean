import SolitonClassification.Limits.MinimumStressLimit
import SolitonClassification.Limits.RotationLimit

/-! # Stress return forces a half revolution except in the circular limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Ellipse.half_revolution {Y W : ℝ → ℂ} (e : Ellipse Y W)
    {L : ℝ} (p : 0<L) (v : ‖W L‖=1) :
    ratio Y=1 ∨ ∃ q : ℕ, 1≤q ∧ angleFrom W 0 L=q*π := by
  by_cases c : ratio Y=1
  · exact .inl c
  right
  have i := (e.ratio_bounds.2).lt_of_ne c
  have j : 0<1-ratio Y^2 := by nlinarith [e.ratio_bounds.1]
  rw [←radius_sq,e.weight,weight_sq] at v
  have a : sin (angleFrom W 0 L)=0 := by
    apply sq_eq_zero_iff.mp
    exact (mul_eq_zero.mp (show (1-ratio Y^2)*sin (angleFrom W 0 L)^2=0 by
      linarith [cos_sq_add_sin_sq (angleFrom W 0 L)])).resolve_left j.ne'
  obtain ⟨n,k⟩ := sin_eq_zero_iff.mp a
  have u := e.2.2.2.2.1 p
  rw [angle_self,←k] at u
  have b : 0<(n:ℝ) := pos_of_mul_pos_left u pi_pos.le
  have g : 0<n := by exact_mod_cast b
  refine ⟨n.toNat,by omega,?_⟩
  rw [←k,←Int.cast_natCast,Int.toNat_of_nonneg g.le]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.half_revolution
