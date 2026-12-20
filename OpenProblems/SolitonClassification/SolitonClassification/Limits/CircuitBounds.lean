import SolitonClassification.Limits.RecoveredMotion

/-! # Uniform stress and force bounds in the arclength of a periodic support -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

open Radius
namespace Circuit
variable (p : Circuit)

theorem scaled_size (t : ℝ) : p.slow.w t=size p.z (p.A*t)/p.H := by
  have j := p.Hp
  have i := p.Ap
  apply (sq_eq_sq₀ (p.slow.w_nn _) (div_nonneg (size_nn _ _) j.le)).mp
  rw [p.slow.w_sq,div_pow (size _ _),size_sq,Pitch.Orbit.S,Pitch.Orbit.u]
  change ((p.z.k (p.A*t)/p.A)^2/2)^2+(p.z.v (p.A*t)/p.A^2)^2=_
  rw [←p.A_sq];field_simp

def universal := 1+8*(1+(10:ℝ)^128)/constants.d^3

theorem universal_large : 1≤universal := by
  have i := constants.dp
  unfold universal
  exact le_add_of_nonneg_right (by positivity)

theorem load_cap (t : ℝ) : p.tangential t^2+p.slow.F t^2≤universal^2 := by
  have j := p.Hp
  have i := constants.dp
  have h := force_upper p.ap p.peak (p.A*t)
  have z : p.a+|p.b|≤1+10^128 := by linarith only [p.pitch,p.a_le]
  have e : p.tangential t^2+p.slow.F t^2=p.z.R (p.A*t)/p.H := by
    change (p.z.G (p.A*t)/p.A)^2+(p.z.F (p.A*t)/p.A)^2=_
    rw [div_pow,div_pow,p.A_sq,←add_div,add_comm];rfl
  rw [e]
  apply le_trans _ (show universal≤universal^2 by nlinarith [universal_large])
  apply le_trans _ (le_add_of_nonneg_left (show (0:ℝ)≤1 by norm_num))
  rw [div_le_div_iff₀ j (by positivity),mul_comm]
  change constants.d^3*p.z.R (p.A*t)≤8*(1+10^128)*p.H
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by norm_num)) j.le)

theorem force_bound (t : ℝ) : |p.slow.F t|≤universal := by
  nlinarith [sq_abs (p.slow.F t),p.load_cap t,sq_nonneg (p.tangential t),universal_large]

end Circuit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Circuit.scaled_size
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.load_cap
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.force_bound
