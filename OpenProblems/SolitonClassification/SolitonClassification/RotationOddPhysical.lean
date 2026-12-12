import SolitonClassification.RotationOddTest

noncomputable section
open Real MeasureTheory Set
namespace ClosedSimilarity.BernAdj.Reflection

/-- Tangent angle with the initial angle chosen to be zero. -/
def angleFrom (l : ℝ) (k : ℝ → ℝ) (s : ℝ) := ∫ t in l..s,k t

theorem angleFrom_deriv (l : ℝ) {k : ℝ → ℝ} (ck : Continuous k) (s : ℝ) :
    HasDerivAt (angleFrom l k) (k s) s :=
  intervalIntegral.integral_hasDerivAt_right (ck.intervalIntegrable l s)
    ck.stronglyMeasurable.stronglyMeasurableAtFilter ck.continuousAt

end ClosedSimilarity.BernAdj.Reflection

namespace ClosedSimilarity.ClosedUnitFrenetCurve
open BernAdj.Reflection

/-- Physical upper bound and its application. The only two extra estimates
in the implication are the even angle variance and odd energy gap. -/
theorem rotation_odd_reduction (C : ClosedUnitFrenetCurve) {a b x₀ y₀ l : ℝ}
    (shape : ∀ s, C.positionForce s = -a * (-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s) -
      b * ((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (kl : C.positionCurvature l = 0) (xl : C.x l = x₀) (yl : C.y l = y₀)
    (energy : C.period * (∫ s in (0:ℝ)..C.period,C.positionCurvature s ^ 2) ≤ 36 * π) :
    let r := l+C.period/2
    let θ := angleFrom l C.positionCurvature
    let K := oddMass l r C.positionCurvature
    OddEstimates a b l r C.positionCurvature C.positionForce θ ∧
      (evenVariance l r θ ≤ (0.0839*(r-l))^2 * K →
       (0 < K → 45.5*K < (r-l)^2 * oddForm l r C.positionCurvature C.v) →
       K = 0 ∧ b = 0) := by
  let u := C.lowBendingRecenter x₀ y₀
  have ef : u.positionForce = C.positionForce := by rw [u.positionForce_eq,C.positionForce_eq]; rfl
  have law : ∀ s, u.positionForce s = -a*u.normalSupport s - b*u.tangentSupport s :=
    fun s => ef ▸ shape s
  let z := u.centeredSupportProfile law
  have ff : z.force = C.positionForce := funext fun s => (law s).symm.trans (congrFun ef s)
  have pl : z.p l = 0 := by
    change -(C.x l-x₀)*C.ty l + (C.y l-y₀)*C.tx l = 0
    simp [xl,yl]
  have ql : z.q l = 0 := by
    change (C.x l-x₀)*C.tx l + (C.y l-y₀)*C.ty l = 0
    simp [xl,yl]
  rw [C.positionCurvature_eq] at kl energy ⊢
  rw [←ff]
  have ⟨kr,pr,qr⟩ := z.centered_half_marker kl pl ql
  have core := z.centered_return_estimates C.period_pos kl pl ql energy
  have est := odd_estimates z (angleFrom_deriv l z.continuous_k) pl ql pr qr core
  have lr : l ≤ l+C.period/2 := by linarith [C.period_pos]
  exact ⟨est,no_pitch z lr (kl.trans kr.symm) est⟩

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.rotation_odd_reduction
