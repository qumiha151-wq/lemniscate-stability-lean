import LengthGrowth.ActualFlow.RadialGeometricEvolution
import LengthGrowth.ActualFlow.RadialChartMaterial

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener.Coefficients

/-- A single actual normal-motion slice gives the normalized scalar PDE
on each chart, independently of its lifetime. -/
theorem local_radial_equation {m t:ℝ} (hm:0<m) (h:ℝ→ℝ→ℝ) (R τ:ℝ→ℝ)
    (positiveR:0<R t) (pos:∀x,0<1+h (τ t) x)
    (dτ:HasDerivAt τ (1/R t^4) t) (dR:HasDerivAt R (1/(2*R t^3)) t)
    (space:ContDiff ℝ ∞ (h (τ t))) (td:∀x,DifferentiableAt ℝ (fun s=>h s x) (τ t))
    (motion:∀y,(conj (deriv (fun z=>evolvingPosition R τ (coveredRadius m h) z y) t)*
      normal (evolvingPosition R τ (coveredRadius m h) t) y).re = -force (evolvingPosition R τ (coveredRadius m h) t) y) (x:ℝ) :
    HasDerivAt (fun s=>h s x)
      (radialRhs (realJet m (h (τ t)) 0 x) (realJet m (h (τ t)) 1 x)
        (realJet m (h (τ t)) 2 x) (realJet m (h (τ t)) 3 x) (realJet m (h (τ t)) 4 x)) (τ t) := by
  let y:=m*x
  have yx : y/m=x := mul_div_cancel_left₀ x hm.ne'
  let a:=deriv (fun s=>h s x) (τ t)
  have time : HasDerivAt (fun s=>h s x) a (τ t) := (td x).hasDerivAt
  let G:=fun j z=>realJet m (h (τ t)) j (z/m)
  have jr (z) : HasDerivAt (coveredRadius m h (τ t)) (G 1 z) z := by
    change HasDerivAt (fun w=>1+h (τ t) (w/m)) (realJet m (h (τ t)) 1 (z/m)) z
    simpa only [realJet,iteratedDeriv_zero,pow_zero,one_mul] using
      (covered_jet_derivative m (h (τ t)) space 0 z).const_add 1
  have chain (j z) : HasDerivAt (G j) (G (j+1) z) z := covered_jet_derivative m _ space j z
  have val : HasDerivAt (fun z=>coveredRadius m h z y) a (τ t) := by
    simpa only [coveredRadius,yx] using time.const_add 1
  have eqn := radial_pde_of_normal_motion positiveR (fun z=>pos (z/m)) dτ dR
    val jr (chain 1) (chain 2) (chain 3) (motion y)
  apply time.congr_deriv
  simpa only [coveredRadius,G,yx,realJet,pow_zero,one_mul,iteratedDeriv_zero,add_sub_cancel_left] using eqn

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.local_radial_equation
