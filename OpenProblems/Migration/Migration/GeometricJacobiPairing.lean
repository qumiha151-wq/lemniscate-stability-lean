import Migration.GeometricForceVariation

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {I : Set ℝ} (C : SmoothPeriodicImmersion I) {Z : ℝ→ℝ→ℝ}

/-- The physical force variation and the measure correction in the Jacobi
energy give precisely the existing scalar pairing at each material label. -/
theorem normalPath_force_pairing (path : C.IsNormalPath Z) {t : ℝ} (ht : t∈I) (u : ℝ) :
    let γ:=C.position t
    let z:=Z t
    let J:=scalarArcJet γ z
    (-z u*deriv (fun v=>force (C.position v) u) t+(1/2)*curvature γ u*force γ u*(z u)^2)=
      NormalJacobi.pairing (curvature γ u) (curvatureGradient γ u) (curvatureSecond γ u)
        (z u) (J 1 u) (J 2 u) (J 4 u) := by
  rw [(C.normalPath_force_hasDerivAt path ht u).deriv]
  rfl

/-- The reduced Jacobi form integrated in the moving curve's true arclength.
All periodic jets and all endpoint cancellations follow from the immersion. -/
theorem normalPath_integrated_reducedForm (path : C.IsNormalPath Z) {t : ℝ} (ht : t∈I) :
    let γ:=C.position t
    let z:=Z t
    let J:=scalarArcJet γ z
    (∫u in (0:ℝ)..C.period,
      (-z u*deriv (fun v=>force (C.position v) u) t+
        (1/2)*curvature γ u*force γ u*(z u)^2)*speed γ u)=
    ∫u in (0:ℝ)..C.period,
      NormalJacobi.reducedForm (curvature γ u) (curvatureGradient γ u) (z u)
        (J 1 u) (J 2 u)*speed γ u := by
  let γ:=C.position t
  let z:=Z t
  let J:=scalarArcJet γ z
  let k:=curvature γ
  let p:=curvatureGradient γ
  let q:=curvatureSecond γ
  let g:=speed γ
  let A:=fun u=>NormalJacobi.pairing (k u) (p u) (q u) (z u) (J 1 u) (J 2 u) (J 4 u)*g u
  let B:=fun u=>NormalJacobi.reducedForm (k u) (p u) (z u) (J 1 u) (J 2 u)*g u
  let flux:=fun u=>J 1 u*J 2 u-z u*J 3 u-(5/2)*(k u)^2*z u*J 1 u-(7/2)*k u*p u*(z u)^2
  have sm:=C.position_slice_smooth ht
  have reg:=C.immersion t ht
  have per:=C.periodic t ht
  have cz:=C.normalPath_scalar_smooth path ht
  have pz : Function.Periodic z C.period:=C.normalPath_scalar_periodic path ht
  have sj (n : ℕ) : ContDiff ℝ ∞ (J n) := scalarArcJet_smooth sm reg cz n
  have dj:=scalarArcJet_hasDerivAt sm reg cz
  have pj (n : ℕ) : Function.Periodic (J n) C.period := by
    induction n with
    | zero => exact pz
    | succ n ih => exact arcDerivative_periodic sm per ((sj n).differentiable (by simp)) ih
  have ck:=curvature_smooth sm reg
  have cp:=curvatureGradient_smooth sm reg
  have cq:=curvatureSecond_smooth sm reg
  have cg:=speed_smooth sm reg
  have contA : Continuous A := by
    have hs:=fun n=>(sj n).continuous
    have h1 : Continuous k:=ck.continuous
    have h2 : Continuous p:=cp.continuous
    have h3 : Continuous q:=cq.continuous
    have h4 : Continuous g:=cg.continuous
    have h5 : Continuous z:=cz.continuous
    dsimp only [A,NormalJacobi.pairing]
    fun_prop
  have contB : Continuous B := by
    have hs:=fun n=>(sj n).continuous
    have h1 : Continuous k:=ck.continuous
    have h2 : Continuous p:=cp.continuous
    have h4 : Continuous g:=cg.continuous
    have h5 : Continuous z:=cz.continuous
    dsimp only [B,NormalJacobi.reducedForm]
    fun_prop
  have ind (u : ℝ) : HasDerivAt flux (A u-B u) u := by
    have dk : HasDerivAt k (g u*p u) u:=hasDerivAt_speed_smul_arcDerivative reg (ck.differentiable (by simp)) u
    have dp : HasDerivAt p (g u*q u) u:=hasDerivAt_speed_smul_arcDerivative reg (cp.differentiable (by simp)) u
    have dz (n : ℕ) : HasDerivAt (J n) (g u*J (n+1) u) u:=dj n u
    have dz0 : HasDerivAt z (g u*J 1 u) u:=dz 0
    have d:=(((((dz 1).mul (dz 2)).sub (dz0.mul (dz 3))).sub
      (((((dk.pow 2).const_mul (5/2)).mul dz0).mul (dz 1)))).sub
      ((((dk.const_mul (7/2)).mul dp).mul (dz0.pow 2))))
    apply d.congr_deriv
    simp only [A,B,NormalJacobi.pairing,NormalJacobi.reducedForm,Pi.pow_apply,Pi.mul_apply,
      Nat.reduceAdd]
    ring
  have pk : Function.Periodic k C.period := curvature_periodic sm reg per
  have pp : Function.Periodic p C.period := curvatureGradient_periodic sm reg per
  have pf : Function.Periodic flux C.period := by
    intro u
    simp only [flux,pj 1 u,pj 2 u,pj 3 u,pz u,pk u,pp u]
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=C.period) (fun u _=>ind u)
    ((contA.sub contB).intervalIntegrable ..)
  have ends : flux C.period=flux 0 := by simpa using pf 0
  rw [ends,sub_self,intervalIntegral.integral_sub (contA.intervalIntegrable ..) (contB.intervalIntegrable ..)] at h
  have geometric (u : ℝ) :
      (-z u*deriv (fun v=>force (C.position v) u) t+(1/2)*k u*force γ u*(z u)^2)*g u=A u :=
    congrArg (fun a:ℝ=>a*g u) (C.normalPath_force_pairing path ht u)
  calc _ = ∫u in (0:ℝ)..C.period,A u := intervalIntegral.integral_congr (fun u _=>geometric u)
       _ = _ := sub_eq_zero.mp h

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.normalPath_integrated_reducedForm
