import SolitonClassification.Limits.StressWindow
import SolitonClassification.Limits.ArcCorrector
import SolitonClassification.Limits.LengthScale

/-! # A weighted phase corrector for bending -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace StressWindow
variable {z : Motion} {C α : ℝ} (a : StressWindow z C α)
include a

theorem clock_bound {t : ℝ} (h : C*α^2≤z.w t) :
    |2*α^3*z.clock t-z.r t|≤α := by
  obtain ⟨i,_⟩ := a.high h
  have j := a.pos
  rw [Motion.clock,show 2*α^3*(z.h*z.r t/2-z.m t*z.F t/(2*z.w t))-z.r t =
    -(α^3*(z.m t*z.F t)/z.w t) by
      rw [mul_sub,show 2*α^3*(z.h*z.r t/2)=z.r t by linear_combination z.r t*a.eq]
      field_simp;ring,abs_neg,abs_div,abs_mul,abs_of_pos i,abs_of_pos (by positivity : 0<α^3),
      abs_mul,div_le_iff₀ i]
  have u : |z.m t| * |z.F t|≤C :=
    (mul_le_of_le_one_left (abs_nonneg _) (z.m_bound i)).trans (a.force t)
  exact (mul_le_mul_of_nonneg_left u (by positivity : 0≤α^3)).trans
    (by rw [show α^3*C=α*(C*α^2) by ring];gcongr)

theorem clock_positive {t : ℝ} (h : C*α^2≤z.w t) : 0<z.clock t := by
  have j := a.pos
  exact pos_of_mul_pos_right
    (show 0<2*α^3*z.clock t by linarith [(a.high h).2,(abs_le.mp (a.clock_bound h)).1])
    (by positivity)

theorem energy_identity {x : ℝ} {g : ℝ → ℝ} (h : C*α^2≤z.w x)
    (d : HasDerivAt g (z.clock x) x) (l : M (g x)=z.m x) :
    HasDerivAt (fun t => α^3*(z.r t*excess (g t)))
      (z.density x-γ*z.w x-α^3*(z.m x*z.F x*(z.m x^2-γ)-z.v x*z.F x*excess (g x))/z.r x) x := by
  have p := (a.high h).1
  have i := z.r_pos p
  apply (((z.r_d p).mul ((excess_d (g x)).comp x d)).const_mul (α^3)).congr_deriv
  have e : z.density x=z.w x*z.m x^2 := by
    rw [Motion.density,Motion.m,div_pow,z.r_sq]
    field_simp
  rw [e,l,Motion.clock]
  field_simp
  simp only [z.r_sq,Function.comp_apply]
  linear_combination 2*z.w x^2*z.r x*(z.m x^2-γ)*a.eq

end StressWindow

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.StressWindow.clock_bound
#print axioms ClosedSimilarity.Limits.StressWindow.clock_positive
#print axioms ClosedSimilarity.Limits.StressWindow.energy_identity
