import SolitonClassification.Limits.AverageMap

/-! # Adding an exact derivative sets the mean to zero on the reference circle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Averaging

def gauge (q : ℝ) := 3*lead q/2

def flux (q : ℝ) (p : Input) : Signal :=
  let x := p.1.1.1.1
  let y := p.1.1.1.2
  mult p • (observation x y ((height p:ℂ)⁻¹)+
    ((gauge q:ℂ)*Complex.I) • embed (B₂ x y)+
    Averaging.pair (errR p.1.1 p.2) (errI p.1.1 p.2))

def reduced (q : ℝ) (z : Body) : ℂ :=
  (z.2.1:ℂ)⁻¹*cubic z.1.1 z.1.2-(lead q:ℂ)*z.1.2*Complex.I

theorem flux_mean (q : ℝ) (x : Body) (ψ : ℝ) :
    mean (flux q ((x,ψ),0))=mult ((x,ψ),0)*reduced q x := by
  simp only [flux,mean_spin,linear,observation_mean,pure_real,heading_mean,mean_pair,
    (unforced x).1,(unforced x).2,map_zero,reduced,height,gauge]
  push_cast;ring

theorem reduced_zero (q : ℝ) : reduced q (rest q)=0 := by
  simp only [reduced,cubic,Cubic.re,Cubic.im,lead,rest,body]
  push_cast
  ring

theorem centered (q ψ : ℝ) : mean (flux q (base q ψ))=0 := by
  rw [base,flux_mean,reduced_zero,mul_zero]

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.flux_mean
#print axioms ClosedSimilarity.Limits.Selected.Response.reduced_zero
#print axioms ClosedSimilarity.Limits.Selected.Response.centered
