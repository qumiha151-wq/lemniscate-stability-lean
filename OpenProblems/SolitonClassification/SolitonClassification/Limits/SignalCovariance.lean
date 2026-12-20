import SolitonClassification.Limits.ShiftedHeading

/-! # The centered signal transforms by the clock factor and a fixed rotation -/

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

def measured (x y w m ψ : ℝ) (k : Forcing) : Input := ((body x y w m,ψ),k)

theorem covariance (q x y w m ψ c d : ℝ) (k : Forcing) :
    flux q (measured x y w (m*c) (ψ-d) k)=
    (spin (-(2*d))*(c:ℂ)) • flux q (measured x y w m ψ k) := by
  have h : (((m*c:ℝ):ℂ)*spin (2*(ψ-d)))=
      spin (-(2*d))*(c:ℂ)*((m:ℂ)*spin (2*ψ)) := by
    rw [show 2*(ψ-d)= -(2*d)+2*ψ by ring,spin_add,Complex.ofReal_mul];ring
  simp only [flux,measured,mult,height,body,errR,errI,correct,h,mul_smul]

theorem value_same {s t : ℝ} (a : ∀ f, atPhase f s=atPhase f t) (g : Signal) :
    Averaging.value g s=Averaging.value g t := by
  exact Complex.ext (a (project Complex.reCLM g)) (a (project Complex.imCLM g))

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.covariance
#print axioms ClosedSimilarity.Limits.Selected.Response.value_same
