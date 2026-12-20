import SolitonClassification.Limits.MarkedClock

/-! # The centered signal is the derivative of a corrected periodic potential -/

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

def potential (p : Arc) (q H t : ℝ) : ℂ :=
  (H:ℂ)^2*p.argument H⁻¹ t+(gauge q:ℂ)*spin (2*p.ψ t)

def argumentInput (p : Arc) (m t : ℝ) (k : Forcing) : Input :=
  ((body (p.x t) (p.y t) (p.w t) m,p.ψ t),k)

def sampleError (p : Arc) (k : Forcing) (t : ℝ) :=
  p.forcing k.1 (atPhase (wr k) (p.θ t)) (atPhase (wi k) (p.θ t)) t

theorem read_signal (p : Arc) (q m t : ℝ) (k : Forcing) :
    Averaging.value (flux q (argumentInput p m t k)) (p.θ t)=
      (m:ℂ)*(((p.w t:ℂ)⁻¹*p.remainder t+sampleError p k t)+
        (gauge q:ℂ)*p.sample B₂ t*Complex.I*spin (2*p.ψ t)) := by
  have j (x y : Signal) (s : ℝ) : Averaging.value (x+y) s=
      Averaging.value x s+Averaging.value y s := rfl
  have u (a : ℂ) (f : Signal) (s : ℝ) :
      Averaging.value (a • f) s=a*Averaging.value f s := rfl
  have b (f : Wave) (s : ℝ) : Averaging.value (embed f) s=(atPhase f s:ℂ) := rfl
  simp only [flux,argumentInput,mult,height,observation,u,j,b,pair_at,errR_at,errI_at]
  simp only [body,sampleError,Arc.forcing,Arc.remainder,Arc.sample]
  ring

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.read_signal
