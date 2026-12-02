import SolitonClassification.ComplexStressMonicContinuation
import SolitonClassification.ComplexStressLocalExistence

noncomputable section
open Complex Metric Set
namespace ClosedSimilarity.ComplexStress

theorem stress_uniform_existence (a b : ℂ) : UniformLocalExistence a b := by
  intro B hB
  refine ⟨existenceRadius a b B,existenceRadius_pos a b hB,?_⟩
  intro x u hu
  obtain ⟨Y,init,an,diff⟩:=stress_holomorphic_disk a b hB x u hu
  exact ⟨Y,init,an,diff⟩

theorem integral_profile_constant {a b L : ℝ} (p : PeriodicSupportProfile a b L) (hL : 0<L)
    (hyp : MeromorphicCurvature.EntireIntegralTrace p.k) :
    ∃K : ℝ,K≠0 ∧ ∀s,p.k s=K := by
  obtain ⟨f,an,rep⟩:=entire_trace_of_integral p (stress_uniform_existence a b) hyp
  exact MeromorphicCurvature.entire_profile_constant p hL an rep

end ClosedSimilarity.ComplexStress
namespace ClosedSimilarity.ClosedUnitFrenetCurve

/-- Monicity over entire coefficient functions alone forces a covered circle.
No meromorphic extension, covering charts, or growth condition on curvature
is among the hypotheses. The trace relation only needs to hold on a set
with a finite real accumulation point. -/
theorem entire_integral_curvature_circle (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (hyp : MeromorphicCurvature.EntireIntegralTrace c.k) :
    ∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  obtain ⟨K,kn,flat⟩:=ComplexStress.integral_profile_constant p c.period_pos (hk ▸ hyp)
  rw [hk] at flat
  obtain ⟨O,Z,zn,pos⟩:=c.low_bending_circle_parametrization K kn flat
  exact ⟨K,O,Z,kn,zn,flat,pos⟩

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.entire_integral_curvature_circle

