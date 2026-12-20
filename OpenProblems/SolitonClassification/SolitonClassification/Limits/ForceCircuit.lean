import SolitonClassification.Limits.ExponentialEstimate

/-! # The abstract hypotheses require only periodic curvature and force -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

open Radius

/-- No closure of the tangent or position is assumed. -/
structure Circuit where
  a : ℝ
  b : ℝ
  z : Pitch.Orbit a b
  ap : 0<a
  normalized : a^2+b^2=1 ∨ a=1
  o : ℝ
  peak : ∀ t, size z t≤size z o

namespace Circuit
variable (p : Circuit)

def H := size p.z p.o
def A := √p.H
def length := p.z.period/p.A
def D := (p.a:ℂ)+(p.b:ℂ)*Complex.I

theorem Hp : 0<p.H := by
  obtain ⟨t,h⟩ := p.z.moving
  have j := size_sq p.z t
  have v := p.peak t
  rw [Pitch.Orbit.S] at j
  unfold H
  nlinarith [sq_pos_of_ne_zero h,sq_nonneg (p.z.u t),size_nn p.z t]
theorem Ap : 0<p.A := Real.sqrt_pos.mpr p.Hp
theorem A_sq : p.A^2=p.H := Real.sq_sqrt p.Hp.le
theorem length_pos : 0<p.length := div_pos p.z.pos p.Ap
theorem D_ne : p.D≠0 := by
  intro h
  have j := congrArg Complex.re h
  simp only [D,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,Complex.zero_re] at j
  exact p.ap.ne' j

theorem pitch : |p.b|≤10^128*p.a := p.z.pitch p.ap.le
theorem a_le : p.a≤1 := by
  rcases p.normalized with h|h
  · nlinarith [sq_nonneg p.b]
  exact h.le
theorem lower_a : 1≤p.a+|p.b| := by
  rcases p.normalized with h|h
  · nlinarith [p.ap,abs_nonneg p.b,sq_abs p.b]
  linarith [abs_nonneg p.b]

end Circuit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Circuit.Hp
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.pitch
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.D_ne
