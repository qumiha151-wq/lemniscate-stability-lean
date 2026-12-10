import LengthGrowth.ActualFlow.ArclengthIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval
namespace LengthGrowth.StressPhase

def amplitude (h:ℝ) (k p:ℝ):=Real.sqrt (h^4+k^4/4+p^2)

theorem amplitude_pos {h:ℝ} (hh:0<h) (k p:ℝ):0<amplitude h k p :=
  Real.sqrt_pos.mpr (by positivity)

theorem amplitude_sq (h k p:ℝ):(amplitude h k p)^2=h^4+k^4/4+p^2 :=
  Real.sq_sqrt (by positivity)

theorem amplitude_derivative {h:ℝ} (hh:0<h) {k p:ℝ→ℝ} {u F:ℝ}
    (dk:HasDerivAt k (p u) u) (dp:HasDerivAt p (F-k u^3/2) u):
    HasDerivAt (fun x=>amplitude h (k x) (p x)) (p u*F/amplitude h (k u) (p u)) u := by
  have z:0<h^4+k u^4/4+p u^2:=by positivity
  have d:=(((hasDerivAt_const u (h^4)).add ((dk.pow 4).div_const 4)).add (dp.pow 2)).sqrt z.ne'
  apply d.congr_deriv
  change (0+4*k u^3*p u/4+2*p u^1*(F-k u^3/2))/(2*Real.sqrt (h^4+k u^4/4+p u^2))=
    p u*F/Real.sqrt (h^4+k u^4/4+p u^2)
  field_simp [(Real.sqrt_pos.mpr z).ne']
  ring

/-- Exact regularized spatial primitive for the signed cubic phase moment. -/
theorem phase_primitive {h:ℝ} (hh:0<h) {k p:ℝ→ℝ} {u F:ℝ}
    (dk:HasDerivAt k (p u) u) (dp:HasDerivAt p (F-k u^3/2) u):
    HasDerivAt (fun x=>p x/Real.sqrt (amplitude h (k x) (p x)))
      ((1-(p u/amplitude h (k u) (p u))^2/2)*F/Real.sqrt (amplitude h (k u) (p u))-
        k u^3/(2*Real.sqrt (amplitude h (k u) (p u)))) u := by
  let a:=amplitude h (k u) (p u)
  have za:0<a:=amplitude_pos hh _ _
  have q:0<Real.sqrt a:=Real.sqrt_pos.mpr za
  have d:=dp.div ((amplitude_derivative hh dk dp).sqrt za.ne') q.ne'
  apply d.congr_deriv
  change ((F-k u^3/2)*Real.sqrt a-p u*((p u*F/a)/(2*Real.sqrt a)))/(Real.sqrt a)^2=_
  change _=(1-(p u/a)^2/2)*F/Real.sqrt a-k u^3/(2*Real.sqrt a)
  field_simp [za.ne',q.ne']
  linear_combination (norm := ring_nf) (F*p u^2)*(Real.sq_sqrt za.le)

/-- The recurrence for all polynomial amplitude moments of the unregularized
quartic oscillator, with its exact force error. -/
theorem polynomial_primitive {k p:ℝ→ℝ} {u F:ℝ} (j:ℕ)
    (dk:HasDerivAt k (p u) u) (dp:HasDerivAt p (F-k u^3/2) u):
    HasDerivAt (fun x=>k x^(j+1)*p x)
      (((j:ℝ)+1)*k u^j*((p u)^2+(k u)^4/4)-
        ((j:ℝ)+3)*k u^(j+4)/4+k u^(j+1)*F) u := by
  apply ((dk.pow (j+1)).mul dp).congr_deriv
  push_cast
  simp only [Pi.pow_apply,pow_add,pow_one]
  ring

end LengthGrowth.StressPhase
#print axioms LengthGrowth.StressPhase.polynomial_primitive
#print axioms LengthGrowth.StressPhase.phase_primitive
