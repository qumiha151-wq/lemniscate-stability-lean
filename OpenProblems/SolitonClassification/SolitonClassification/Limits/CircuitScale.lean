import SolitonClassification.Limits.ForceCircuit

/-! # The slow Frenet equations with force as a primary coordinate -/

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

def K (t : ℝ) := p.z.k (p.A*t)/p.A
def J (t : ℝ) := p.z.v (p.A*t)/p.A^2
def F (t : ℝ) := p.z.F (p.A*t)/p.A
def tangential (t : ℝ) := p.z.G (p.A*t)/p.A
def tangent (t : ℝ) := spin (p.H*cumulative p.K t)

theorem dK (t : ℝ) : HasDerivAt p.K (p.H*p.J t) t := by
  have := p.Ap
  apply (((p.z.dk _).comp t (hasDerivAt_const_mul p.A)).div_const _).congr_deriv
  rw [J,←p.A_sq];field_simp

theorem dJ (t : ℝ) : HasDerivAt p.J (p.F t-p.H*p.K t^3/2) t := by
  have := p.Ap
  apply (((p.z.dv _).comp t (hasDerivAt_const_mul p.A)).div_const _).congr_deriv
  rw [F,K,←p.A_sq];field_simp

theorem dF (t : ℝ) : HasDerivAt p.F (p.H*p.K t*p.tangential t-p.b) t := by
  have := p.Ap
  apply (((p.z.dF _).comp t (hasDerivAt_const_mul p.A)).div_const _).congr_deriv
  rw [K,tangential,←p.A_sq];field_simp

theorem dG (t : ℝ) : HasDerivAt p.tangential (p.a-p.H*p.K t*p.F t) t := by
  have := p.Ap
  apply (((p.z.dG _).comp t (hasDerivAt_const_mul p.A)).div_const _).congr_deriv
  rw [K,F,←p.A_sq];field_simp

theorem dT (t : ℝ) : HasDerivAt p.tangent
    ((p.H:ℂ)*p.K t*Complex.I*p.tangent t) t := by
  have k := cumulative_d (Pitch.cont p.dK) t
  apply (((k.const_mul p.H).ofReal_comp.mul_const Complex.I).cexp).congr_deriv
  simp only [tangent,spin,Complex.ofReal_mul]
  ring

end Circuit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Circuit.dK
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.dJ
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.dF
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.dG
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.dT
