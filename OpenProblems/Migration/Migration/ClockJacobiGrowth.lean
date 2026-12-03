import Migration.MaterialJacobiTransport

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {J : Set ℝ}

theorem physicalLaunchEnergy_nonnegative (B : ℝ→SmoothPeriodicImmersion J) (r t : ℝ) :
    0≤physicalLaunchEnergy B r t := by
  apply intervalIntegral.integral_nonneg (B r).period_pos.le
  intro u _
  change 0≤(launchNormal B r t u)^2/2*‖deriv ((B r).position t) u‖
  positivity

/-- Multiply the physical spectral bound by the derivative of the common
reference clock. The two bounds use the radius at the same observation. -/
theorem clocked_rate_of_radius {thetaDot radius spectralRate E Q : ℝ} (nonneg : 0≤E)
    (clockPos : 0≤thetaDot) (rad : 0<radius)
    (rateNonneg : 0≤spectralRate)
    (clock : thetaDot≤(1005/1000:ℝ)*radius^4)
    (physical : Q≤2*(spectralRate/radius^4)*E) :
    thetaDot*Q≤2*((1005/1000:ℝ)*spectralRate)*E := by
  have q:=mul_le_mul_of_nonneg_left physical clockPos
  have mult : 0≤2*(spectralRate/radius^4)*E:=by positivity
  have z:=mul_le_mul_of_nonneg_right clock mult
  calc _ ≤ thetaDot*(2*(spectralRate/radius^4)*E) := q
       _ ≤ ((1005/1000:ℝ)*radius^4)*(2*(spectralRate/radius^4)*E) := z
       _ = _ := by field_simp [rad.ne']

/-- Propagation of the actual norm in the common strictly forward clock.
Only the product of physical spectral growth and the current clock speed
is bounded above. -/
theorem clockedLaunchNorm_growth (B : ℝ→SmoothPeriodicImmersion J) (θ : ℝ→ℝ)
    {r a b K : ℝ} (ab : a≤b)
    (cont : ContinuousOn (fun x=>physicalLaunchEnergy B r (θ x)) (Icc a b))
    (clock : ∀x∈Ioo a b,DifferentiableAt ℝ θ x)
    (o : ∀x,x∈Ioo a b→MaterialObservation B r (θ x))
    (spectral : ∀x,x∈Ioo a b→
      deriv θ x*materialJacobiForm B r (θ x)≤2*K*physicalLaunchEnergy B r (θ x)) :
    physicalLaunchNorm B r (θ b)≤physicalLaunchNorm B r (θ a)*Real.exp (K*(b-a)) := by
  let E:=fun x=>physicalLaunchEnergy B r (θ x)
  let R:=fun x=>deriv θ x*materialJacobiForm B r (θ x)
  have rate (x : ℝ) (hx : x∈Ioo a b) : HasDerivAt E (R x) x := by
    apply ((o x hx).hasDerivAt.comp x (clock x hx).hasDerivAt).congr_deriv
    exact mul_comm _ _
  have sh:=scalarJacobiEnergy_growth (E:=E) (R:=R) (K:=2*K) ab cont rate spectral
  have id : Real.exp (2*K*(b-a))=(Real.exp (K*(b-a)))^2 := by
    rw [←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [id] at sh
  unfold physicalLaunchNorm
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (physicalLaunchEnergy_nonnegative B r (θ b))),mul_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num) (physicalLaunchEnergy_nonnegative B r (θ a)))]
  change E b≤E a*_ at sh
  change 2*E b≤2*E a*_
  linarith only [sh]

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.clockedLaunchNorm_growth
