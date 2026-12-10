import Migration.RestartGaugeLift
import Migration.RestartFieldAngular

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.NativeGauge
open Flow GeometricRate
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

theorem mean_ofReal (period:D.period=Field.period) (f:ℝ→ℝ) :
    Field.spaceMean (fun y=>(f y:ℂ))=(mean D f:ℂ) := by
  rw [Field.spaceMean,mean,period,intervalIntegral.integral_ofReal,Complex.real_smul]
  push_cast
  ring

private theorem real_jets (f:ℝ→ℝ) (smooth:ContDiff ℝ 4 f) :
    deriv (fun s=>(f s:ℂ))=(fun s=>((iteratedDeriv 1 f s:ℝ):ℂ)) ∧
    deriv (deriv (fun s=>(f s:ℂ)))=(fun s=>((iteratedDeriv 2 f s:ℝ):ℂ)) := by
  have first : deriv (fun s=>(f s:ℂ))=(fun s=>((iteratedDeriv 1 f s:ℝ):ℂ)) := by
    funext s
    simpa only [iteratedDeriv_one] using (smooth.differentiable (by decide) s).hasDerivAt.ofReal_comp.deriv
  refine ⟨first,?_⟩
  rw [first]
  funext s
  rw [show iteratedDeriv 2 f=deriv (iteratedDeriv 1 f) from iteratedDeriv_succ]
  exact (smooth.differentiable_iteratedDeriv 1 (by decide) s).hasDerivAt.ofReal_comp.deriv

/-- The two primitive hypotheses of the complex angular Fourier theorem
follow directly from the actual flow, true uniform coordinates, and the
choice that physical tangential velocity has zero spatial mean. -/
theorem complex_primitive (flow:D.HasElasticNormalVelocity) (uniform:Uniform D)
    (period:D.period=Field.period) {t:ℝ} (ht:t∈J) (f:ℝ→ℝ) (smooth:ContDiff ℝ 4 f)
    (lift:∀s,tangent (D.position t) s=direction (f s))
    (zeroTangential:mean D (D.frameTangential t)=0) :
    let g:=fun y=>(f y:ℂ)
    let p:=fun y=>(primitive D t y:ℂ)
    (∀s, HasDerivAt p
      ((deriv (deriv g) s)^2-(deriv g s)^4/2-
      Field.spaceMean (fun y=>(deriv (deriv g) y)^2-(deriv g y)^4/2)) s) ∧
      Field.spaceMean p=0 := by
  dsimp only
  obtain ⟨d1,d2⟩:=real_jets f smooth
  rw [d2,d1]
  let H:=fun y=>(iteratedDeriv 2 f y)^2-(iteratedDeriv 1 f y)^4/2
  have castH : (fun y=>((iteratedDeriv 2 f y:ℝ):ℂ)^2-((iteratedDeriv 1 f y:ℝ):ℂ)^4/2)=
    (fun y=>(H y:ℂ)) := by funext y;dsimp [H];push_cast;rfl
  rw [castH,mean_ofReal D period]
  constructor
  · intro s
    have d:HasDerivAt (fun y=>(primitive D t y:ℂ)) ((H s-mean D H:ℝ):ℂ) s :=
      (lifted_primitive_deriv D flow uniform ht f smooth lift s).ofReal_comp
    convert d using 1
    dsimp [H]
    push_cast
    rfl
  · rw [mean_ofReal D period,mean_primitive D uniform ht,zeroTangential,mul_zero,Complex.ofReal_zero]

end MigrationGeometry.RestartDuhamel.NativeGauge
#print axioms MigrationGeometry.RestartDuhamel.NativeGauge.complex_primitive
