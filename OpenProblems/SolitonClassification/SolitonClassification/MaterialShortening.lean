import SolitonClassification.OneWayPassage
import SolitonClassification.DoubleForceCenter
import SolitonClassification.NashCircleGenerators

noncomputable section
open Set Filter
open scoped Topology
namespace ClosedSimilarity.PeriodicSupportProfile

theorem force_slope_at_inflection {a b L:ℝ} (z:PeriodicSupportProfile a b L) {t:ℝ} (h:z.k t=0) :
    deriv z.force t= -b := by
  have d:HasDerivAt z.force (-b) t := by
    apply (((z.dp t).const_mul (-a)).sub ((z.dq t).const_mul b)).congr_deriv
    simp [h]
  exact d.deriv

/-- Sign agreement only at arbitrarily low curvature is enough to eliminate
angular speed, apart from a constant-curvature support. -/
theorem aligned_inflections_classification {a b L ε:ℝ} (z:PeriodicSupportProfile a b L)
    (ha:0<a) (hL:0<L) (pos:0<ε) (align:∀s,|z.k s|<ε→0≤z.k s*z.force s) :
    b=0 ∨ ∃K:ℝ,K≠0 ∧ K^4=2*a ∧ (∀s,z.k s=K) ∧ (∀s,z.p s= -1/K) ∧ (∀s,z.q s=0) := by
  by_cases same:∃K,∀s,z.k s=K
  · obtain ⟨K,hk⟩:=same
    have one:(∀s,0≤z.k s) ∨ (∀s,z.k s≤0) := by
      rcases le_total 0 K with p|n
      · exact Or.inl (fun s=>(hk s).symm ▸ p)
      · exact Or.inr (fun s=>(hk s).symm ▸ n)
    obtain ⟨κ,nz,eq,k,_,p,q⟩:=z.one_sign_centered_circle ha hL one
    exact Or.inr ⟨κ,nz,eq,k,p,q⟩
  left
  obtain ⟨⟨l,kl⟩,⟨r,kr⟩⟩:=z.both_curvature_excursions ha hL same
  have rms:=z.curvatureRMS_pos ha hL
  have kl0:z.k l<0:=by linarith
  have kr0:0<z.k r:=by linarith
  have cf:Continuous z.force:=(continuous_const.mul z.continuous_p).sub (continuous_const.mul z.continuous_q)
  have pf:Function.Periodic z.force L:=fun s=>by simp only [force,z.periodic_p s,z.periodic_q s]
  rcases lt_trichotomy b 0 with bn|bz|bp
  · exfalso
    have al (s:ℝ) (h:|(-z.k) s|<ε) : 0≤(-z.k) s*(-z.force) s := by
      simpa only [Pi.neg_apply,neg_mul_neg] using align s (by simpa only [Pi.neg_apply,abs_neg] using h)
    apply decreasing_force_obstruction pos hL z.continuous_k.neg cf.neg
      (fun t=>congrArg Neg.neg (z.periodic_k t)) (fun t=>congrArg Neg.neg (pf t)) al
      (fun s ks _=>?_) (l:=r) (p:=l) (neg_neg_of_pos kr0) (neg_pos.mpr kl0)
    have sf:=z.force_slope_at_inflection (neg_eq_zero.mp ks)
    rw [show deriv (-z.force) s= -deriv z.force s from deriv.fun_neg, sf,neg_neg]
    exact bn
  · exact bz
  · exact (decreasing_force_obstruction pos hL z.continuous_k cf z.periodic_k pf align
      (fun s ks _=>by rw [z.force_slope_at_inflection ks];exact neg_neg_of_pos bp) kl0 kr0).elim

end ClosedSimilarity.PeriodicSupportProfile
namespace ClosedSimilarity.ClosedUnitFrenetCurve
variable (C:ClosedUnitFrenetCurve)

/-- Physical coordinates and an arbitrary similarity center. The circle
alternative has vanishing tangential support, so its angular generator can
always be dropped from the normal evolution equation. -/
theorem low_curvature_lengthening_classification {a b x₀ y₀ ε:ℝ} (ha:0<a) (pos:0<ε)
    (shape:∀s,C.positionForce s= -a*(-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s)-
      b*((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (align:∀s,|C.positionCurvature s|<ε→0≤C.positionCurvature s*C.positionForce s) :
    b=0 ∨ ∃K:ℝ,K≠0 ∧ K^4=2*a ∧ (∀s,C.positionCurvature s=K) ∧
      (∀s,(C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s=0) ∧
      (∀s,(C.x s-x₀)^2+(C.y s-y₀)^2=(1/K)^2) ∧
      ∃O A:ℂ,A≠0 ∧ ∀s:ℝ,(C.x s:ℂ)+(C.y s:ℂ)*Complex.I=O+A*Complex.exp (((K*s:ℝ):ℂ)*Complex.I) := by
  let u:=C.lowBendingRecenter x₀ y₀
  have ef:u.positionForce=C.positionForce:=by rw [u.positionForce_eq,C.positionForce_eq];rfl
  have law:∀s,u.positionForce s= -a*u.normalSupport s-b*u.tangentSupport s:=fun s=>ef ▸ shape s
  let z:=u.centeredSupportProfile law
  have fk (s:ℝ):z.k s=C.positionCurvature s:=by rw [C.positionCurvature_eq];rfl
  have ff (s:ℝ):z.force s=C.positionForce s:=(law s).symm.trans (congrFun ef s)
  have za (s:ℝ) (h:|z.k s|<ε) : 0≤z.k s*z.force s := by
    rw [fk,ff];exact align s ((fk s) ▸ h)
  rcases z.aligned_inflections_classification ha C.period_pos pos za with b0|⟨K,kn,k4,kk,p,q⟩
  · exact Or.inl b0
  right
  refine ⟨K,kn,k4,(fun s=>(fk s).symm.trans (kk s)),q,?_,C.low_bending_circle_parametrization K kn kk⟩
  intro s
  have u2:=C.unit s
  have N:=p s
  have T:=q s
  change -(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s= -1/K at N
  change (C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s=0 at T
  calc
    _ = ((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s)^2+
        (-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s)^2 := by
      linear_combination -((C.x s-x₀)^2+(C.y s-y₀)^2)*u2
    _ = _ := by rw [N,T];ring

/-- In either alternative the curve satisfies the pure dilation equation
at the very same similarity center. -/
theorem homothetic_of_low_curvature_lengthening {a b x₀ y₀ ε:ℝ} (ha:0<a) (pos:0<ε)
    (shape:∀s,C.positionForce s= -a*(-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s)-
      b*((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (align:∀s,|C.positionCurvature s|<ε→0≤C.positionCurvature s*C.positionForce s) :
    ∀s,C.positionForce s= -a*(-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s) := by
  rcases C.low_curvature_lengthening_classification ha pos shape align with h|⟨_,_,_,_,q,_⟩
  · simpa only [h,zero_mul,sub_zero] using shape
  · intro s;simpa only [q s,mul_zero,sub_zero] using shape s

theorem rotating_shortens_near_inflections {a b x₀ y₀:ℝ} (ha:0<a) (rot:b≠0)
    (shape:∀s,C.positionForce s= -a*(-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s)-
      b*((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (noncircle:¬∃K:ℝ,∀s,C.positionCurvature s=K) {ε:ℝ} (pos:0<ε) :
    ∃s:ℝ, ∀ᶠ t in 𝓝 s, |C.positionCurvature t|<ε ∧ C.positionCurvature t*C.positionForce t<0 := by
  have bad:∃s,|C.positionCurvature s|<ε ∧ C.positionCurvature s*C.positionForce s<0 := by
    by_contra! none
    rcases C.low_curvature_lengthening_classification ha pos shape none with b0|⟨K,_,_,k,_⟩
    · exact rot b0
    · exact noncircle ⟨K,k⟩
  obtain ⟨s,small,neg⟩:=bad
  have ck:Continuous C.positionCurvature:=C.positionCurvature_eq.symm ▸ C.continuous_k
  have cf:Continuous C.positionForce:=C.positionForce_eq.symm ▸ C.continuous_force
  exact ⟨s,(ck.abs.continuousAt.eventually_lt continuousAt_const small).and
    ((ck.mul cf).continuousAt.eventually_lt continuousAt_const neg)⟩

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.low_curvature_lengthening_classification
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.homothetic_of_low_curvature_lengthening
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.rotating_shortens_near_inflections
