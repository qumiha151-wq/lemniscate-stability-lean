import SolitonClassification.Limits.AngularScale

/-! # The coefficient at the circular endpoint agrees with the polynomial angle law -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased

theorem multiplier_eq {q : ℝ} (s : q^2=3*γ) (L : ℝ) :
    (L:ℂ)*factor q/(2*(q:ℂ)*Complex.I)=
      ↑(coefficient 1*(2*heading q L))*Complex.I := by
  have i : q≠0 := by intro r;rw [r] at s;nlinarith [γ_pos]
  have d : 3*omega0^2=γ := freq
  have b : coefficient 1=Q 0/(4*γ) := by
    have e : (4:ℝ)*omega0*D*1^2=4*γ := by rw [D];linear_combination 4*d
    rw [coefficient,e]
    simp [ellipseVariable]
  have f : factor q=↑(Q 0) := by rw [factor,projected s]
  have z : γ=q^2/3 := by linarith only [s]
  rw [b,f,z,heading,div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr i)) Complex.I_ne_zero)]
  have j := Complex.ofReal_ne_zero.mpr i
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem multiplier_im {q : ℝ} (s : q^2=3*γ) (L : ℝ) :
    ((L:ℂ)*factor q/(2*(q:ℂ)*Complex.I)).im=coefficient 1*(2*heading q L) := by
  rw [multiplier_eq s]
  simp

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.multiplier_eq
#print axioms ClosedSimilarity.Limits.Selected.Response.multiplier_im
