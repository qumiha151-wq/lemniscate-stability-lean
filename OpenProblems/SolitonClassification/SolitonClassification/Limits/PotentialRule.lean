import SolitonClassification.Limits.IntrinsicPotential

/-! # The exact force scaling in the derivative of the periodic potential -/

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

variable {p : Arc} {k : Forcing} {t m a b H : ℝ}

theorem scaled_error (e : k.1=H⁻¹) (i : atPhase (wr k) (p.θ t)=H^2*a)
    (j : atPhase (wi k) (p.θ t)=H^2*b) :
    sampleError p k t=(H:ℂ)^2*p.forcing H⁻¹ a b t := by
  rw [sampleError,e,i,j,Arc.forcing,Arc.forcing,p.factorRe,p.factorIm]
  have f : p.errorRe H⁻¹ a b t=atPhase (riseRe (p.data H⁻¹ a b t)) (p.θ t) := by
    simpa only [one_mul] using p.factorRe H⁻¹ a b t 1
  have g : p.errorIm H⁻¹ a b t=atPhase (riseIm (p.data H⁻¹ a b t)) (p.θ t) := by
    simpa only [one_mul] using p.factorIm H⁻¹ a b t 1
  rw [f,g]
  push_cast;ring

theorem potential_d (q : ℝ) (s : p.Follows H⁻¹ t m a b) (h : 0<H)
    (e : k.1=H⁻¹) (i : atPhase (wr k) (p.θ t)=H^2*a)
    (j : atPhase (wi k) (p.θ t)=H^2*b) :
    HasDerivAt (potential p q H)
      (Averaging.value (flux q (argumentInput p m t k)) (p.θ t)) t := by
  apply (((p.identity s).const_mul ((H:ℂ)^2)).add
    ((p.spin_d s).const_mul (gauge q:ℂ))).congr_deriv
  rw [read_signal,scaled_error e i j]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr h.ne',Complex.ofReal_ne_zero.mpr s.wp.ne']

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.scaled_error
#print axioms ClosedSimilarity.Limits.Selected.Response.potential_d
