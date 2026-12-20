import SolitonClassification.Limits.CircuitScale

/-! # Recover position from the force without requiring the frame to close -/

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

def Y (t : ℝ) :=
  (((p.tangential t:ℂ)-(p.F t:ℂ)*Complex.I)*p.tangent t)/p.D

theorem dY (t : ℝ) : HasDerivAt p.Y (p.tangent t) t := by
  apply (((((p.dG t).ofReal_comp).sub ((p.dF t).ofReal_comp.mul_const Complex.I)).mul
    (p.dT t)).div_const p.D).congr_deriv
  simp only [Pi.sub_apply,Complex.ofReal_mul,Complex.ofReal_sub]
  rw [div_eq_iff p.D_ne,D]
  linear_combination -(p.F t:ℂ)*p.H*p.K t*p.tangent t*Complex.I_sq

theorem unit (t : ℝ) : ‖p.tangent t‖=1 := spin_unit _

theorem projection (t : ℝ) : (p.F t:ℂ)*Complex.I*p.tangent t=
    (p.tangent t^2*conj (p.D*p.Y t)-p.D*p.Y t)/2 := by
  rw [Y,mul_div_cancel₀ _ p.D_ne,map_mul,map_sub,map_mul,Complex.conj_ofReal,
    Complex.conj_ofReal,Complex.conj_I]
  have e : p.tangent t*conj (p.tangent t)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,p.unit,one_pow,Complex.ofReal_one]
  linear_combination -(p.tangential t+(p.F t:ℂ)*Complex.I)*p.tangent t/2*e

def slow : Motion where
  h := p.H
  hp := p.Hp
  D := p.D
  Y := p.Y
  T := p.tangent
  K := p.K
  J := p.J
  F := p.F
  unit := p.unit
  dY := p.dY
  dT := p.dT
  dK := p.dK
  dJ := p.dJ
  project := p.projection

theorem rate_eq : p.slow.rate=p.H/√2 := rfl

end Circuit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Circuit.dY
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.projection
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.rate_eq
