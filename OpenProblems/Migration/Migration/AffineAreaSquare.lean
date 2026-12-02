import Migration.ProjectedHeightTransit

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

namespace MigrationGeometry.Flow

/-- The affine-square area flux is the signed curvature times an explicit
square on every genuine regular periodic immersion, including nonconvex ones.
Here the formal normal is the left normal. -/
theorem affine_square_flux {γ : ℝ → ℂ} {P : ℝ} (sm : ContDiff ℝ ∞ γ)
    (reg : ∀ u, deriv γ u ≠ 0) (period : Function.Periodic γ P)
    (H : ℂ →L[ℝ] ℝ) (a : ℝ) :
    (∫ u in (0:ℝ)..P, (H (γ u)+a)^2 * force γ u * speed γ u) =
      ∫ u in (0:ℝ)..P, curvature γ u / 2 *
        (curvature γ u*(H (γ u)+a)+2*H (normal γ u))^2 * speed γ u := by
  let h := fun u => H (γ u)+a
  let q := fun u => H (tangent γ u)
  let z := fun u => H (normal γ u)
  let k := curvature γ
  let j := curvatureGradient γ
  let g := speed γ
  let A := fun u => h u^2*force γ u*g u
  let B := fun u => k u/2*(k u*h u+2*z u)^2*g u
  let C := fun u => j u*h u^2-2*k u*h u*q u-2*q u*z u
  have ch : Continuous h := (H.continuous.comp sm.continuous).add continuous_const
  have cz : Continuous z := H.continuous.comp (normal_smooth sm reg).continuous
  have ck : Continuous k := (curvature_smooth sm reg).continuous
  have cg : Continuous g := (speed_smooth sm reg).continuous
  have ca : Continuous A := ((ch.pow 2).mul (force_smooth sm reg).continuous).mul cg
  have cb : Continuous B := (((ck.div_const _).mul
    (((ck.mul ch).add (cz.const_mul 2)).pow 2))).mul cg
  have der (u : ℝ) : HasDerivAt C (A u-B u) u := by
    have dh : HasDerivAt h (g u*q u) u := by
      simpa only [h,g,q,Function.comp_def,map_smul,smul_eq_mul] using
        (H.hasFDerivAt.comp_hasDerivAt u (position_hasDerivAt sm reg u)).add_const a
    have dq : HasDerivAt q (g u*k u*z u) u := by
      simpa only [g,k,q,z,Function.comp_def,← Complex.real_smul,map_smul,smul_eq_mul] using
        H.hasFDerivAt.comp_hasDerivAt u (tangent_hasDerivAt sm reg u)
    have dz : HasDerivAt z (-(g u*k u)*q u) u := by
      simpa only [g,k,q,z,Function.comp_def,← Complex.ofReal_neg,← Complex.real_smul,
        map_smul,smul_eq_mul] using H.hasFDerivAt.comp_hasDerivAt u (normal_hasDerivAt sm reg u)
    have dk := curvature_hasDerivAt sm reg u
    have dj := curvatureGradient_hasDerivAt sm reg u
    have DD := (((dj.mul (dh.pow 2)).sub (((dk.const_mul 2).mul dh).mul dq)).sub
      ((dq.const_mul 2).mul dz))
    apply DD.congr_deriv
    dsimp only [A,B,force,k,j,g,Pi.mul_apply,Pi.pow_apply]
    ring
  have pC : Function.Periodic C P := by
    intro u
    dsimp only [C,j,k,h,q,z]
    rw [curvatureGradient_periodic sm reg period u,curvature_periodic sm reg period u,
      period u,tangent_periodic sm period u,normal_periodic sm period u]
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=P)
    (fun u _ => der u) ((ca.sub cb).intervalIntegrable ..)
  change (∫ u in (0:ℝ)..P, A u) = ∫ u in (0:ℝ)..P, B u
  rw [intervalIntegral.integral_sub (ca.intervalIntegrable ..) (cb.intervalIntegrable ..)] at ft
  have edge : C P=C 0 := by simpa using pC 0
  linarith

end MigrationGeometry.Flow

