import Migration.ResponseEnergy
import Migration.NormalPathVariation

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I : Set ℝ}

/-- First variation of a weighted length in arbitrary labels. The tangential
component gives the derivative of a periodic scalar, regardless of the normal law. -/
theorem cutoffMass_gauged_hasDerivAt (D : SmoothPeriodicImmersion I) (H : ℂ →L[ℝ] ℝ)
    (p dp : ℝ → ℝ) (der : ∀ x, HasDerivAt p (dp x) x) (cd : Continuous dp)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (D.cutoffMass H p) (D.normalCutoffRate H p dp D.frameNormal t) t := by
  let γ := D.position t
  let A := D.frameTangential t
  let G := fun u => A u * p (H (γ u))
  let F := fun v u => p (H (D.position v u)) * speed (D.position v) u
  let N := fun u => (dp (H (γ u))*H (normal γ u) - curvature γ u*p (H (γ u))) *
    D.frameNormal t u * speed γ u
  have sp : ContDiff ℝ 1 p := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun x => (der x).differentiableAt,by
      rw [show deriv p = dp from funext fun x => (der x).deriv]
      exact cd⟩
  have sf : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => F z.1 z.2) (I ×ˢ (univ : Set ℝ)) :=
    (sp.comp_contDiffOn (H.contDiff.comp_contDiffOn (D.joint_smooth.of_le (by simp)))).mul
      (D.speed_joint_smooth.of_le (by simp))
  have rate := hasDerivAt_intervalIntegral_of_jointC1 (F:=F) (a:=0) (b:=D.period)
    D.time_open sf ht
  have sm : ContDiff ℝ ∞ γ := D.position_slice_smooth ht
  have reg : ∀ u, deriv γ u ≠ 0 := D.immersion t ht
  have sa : ContDiff ℝ ∞ A := D.frameTangential_smooth ht
  have pa : Function.Periodic A D.period := by
    intro u
    simp only [A,frameTangential,D.velocity_periodic ht u,
      tangent_periodic (D.position_slice_smooth ht) (D.periodic t ht) u]
  have sg : ContDiff ℝ 1 G :=
    (sa.of_le (by simp)).mul (sp.comp (H.contDiff.comp (sm.of_le (by simp))))
  have pg : Function.Periodic G D.period := fun u => by
    simp only [G,pa u,γ,D.periodic t ht u]
  have ig : IntervalIntegrable (deriv G) volume 0 D.period :=
    (contDiff_one_iff_deriv.mp sg).2.intervalIntegrable ..
  have zg : (∫ u in (0:ℝ)..D.period, deriv G u) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (sg.differentiable one_ne_zero u).hasDerivAt) ig]
    exact sub_eq_zero.mpr (by simpa only [zero_add] using pg 0)
  have cp := H.continuous.comp sm.continuous
  have cn : Continuous N :=
    ((((cd.comp cp).mul (H.continuous.comp (normal_smooth sm reg).continuous)).sub
      ((curvature_smooth sm reg).continuous.mul (sp.continuous.comp cp))).mul
      (D.frameNormal_smooth ht).continuous).mul (speed_smooth sm reg).continuous
  apply rate.congr_deriv
  change _ = ∫ u in (0:ℝ)..D.period, N u
  calc
    _ = ∫ u in (0:ℝ)..D.period, N u + deriv G u := by
      apply intervalIntegral.integral_congr
      intro u _
      have da : HasDerivAt A (speed γ u * arcDerivative γ A u) u :=
        hasDerivAt_speed_smul_arcDerivative reg (sa.differentiable (by simp)) u
      have dh := H.hasFDerivAt.comp_hasDerivAt u (position_hasDerivAt sm reg u)
      have dg := da.mul ((der _).comp u dh)
      change HasDerivAt G _ u at dg
      have vel : D.velocity t u =
          A u • tangent γ u + D.frameNormal t u • normal γ u :=
        complex_unit_frame_decomposition (tangent_unit reg u) _
      have dt := H.hasFDerivAt.comp_hasDerivAt t (D.position_time_hasDerivAt ht u)
      have df := ((der _).comp t dt).mul (D.speed_time_hasDerivAt ht u)
      change HasDerivAt (fun v => F v u) _ t at df
      change deriv (fun v => F v u) t = N u + deriv G u
      rw [df.deriv,dg.deriv,(D.velocityGradient_components ht u).1,vel]
      simp only [N,map_add,map_smul,smul_eq_mul,Function.comp_apply,A,γ]
      ring
    _ = _ := by rw [intervalIntegral.integral_add (cn.intervalIntegrable ..) ig,zg,add_zero]

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.cutoffMass_gauged_hasDerivAt
