import SolitonClassification.CenteredLeafStress
import SolitonClassification.BernoulliPhysicalCover

noncomputable section
open Filter Set
open scoped Topology
namespace ClosedSimilarity.CenteredMarker
abbrev Space := RadialTurns.State × ℝ × ℝ × ℝ

private def flow (a:ℝ) (x:Space) : Space :=
  (RadialTurns.field a 0 x.1,x.1 0*x.2.2.1,-(5/6)*x.2.2.2-(11/6)*x.1 0*x.2.1,2*x.1 1*x.2.1)

private theorem unique {a:ℝ} {f g:ℝ→Space} (df:∀s,HasDerivAt f (flow a (f s)) s)
    (dg:∀s,HasDerivAt g (flow a (g s)) s) {t:ℝ} (st:f t=g t) : f=g := by
  have base:ContDiff ℝ 1 (RadialTurns.field a 0):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [RadialTurns.field] <;> fun_prop
  have cd:ContDiff ℝ 1 (flow a):=by unfold flow;fun_prop
  have cf:=continuous_iff_continuousAt.mpr fun s=>(df s).continuousAt
  have cg:=continuous_iff_continuousAt.mpr fun s=>(dg s).continuousAt
  let E:={s|f s=g s}
  have closed:IsClosed E:=isClosed_eq cf cg
  have op:IsOpen E:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h:f x=g x:=hx
    obtain ⟨K,V,hV,hK⟩:=(cd.contDiffAt (x:=f x)).exists_lipschitzOnWith
    have fv:∀ᶠ s in 𝓝 x,f s∈V:=cf.continuousAt hV
    have gv:∀ᶠ s in 𝓝 x,g s∈V:=cg.continuousAt (h ▸ hV)
    exact ODE_solution_unique_of_eventually (v:=fun _=>flow a) (s:=fun _=>V)
      (Eventually.of_forall fun _=>hK) (fv.mono fun s hs=>⟨df s,hs⟩)
      (gv.mono fun s hs=>⟨dg s,hs⟩) h
  have univ:=(show IsClopen E from ⟨closed,op⟩).eq_univ ⟨t,st⟩
  exact funext fun x=>(show x∈E from univ.symm ▸ mem_univ x)

theorem force_of_center_slope {a L:ℝ} (z:PeriodicSupportProfile a 0 L) {t:ℝ}
    (kt:z.k t=0) (pt:z.p t=0) (qt:z.q t=0) (vt:z.v t^2=6*a/5) :
    ∀s,z.force s=5/18*z.k s^3 := by
  let D:=fun s=>z.force s-5/18*z.k s^3
  let E:=fun s=>a*z.q s-5/6*z.k s*z.v s
  let A:=fun s=>z.v s^2+z.k s^4/9-6*a/5
  have dD (s:ℝ) : HasDerivAt D (z.k s*E s) s := by
    apply ((((z.dp s).const_mul (-a)).sub ((z.dq s).const_mul 0)).sub (((z.dk s).pow 3).const_mul (5/18))).congr_deriv
    simp only [E];ring
  have dE (s:ℝ) : HasDerivAt E (-(5/6)*A s-(11/6)*z.k s*D s) s := by
    apply (((z.dq s).const_mul a).sub (((z.dk s).const_mul (5/6)).mul (z.dv s))).congr_deriv
    simp only [A,D,PeriodicSupportProfile.force];ring
  have dA (s:ℝ) : HasDerivAt A (2*z.v s*D s) s := by
    apply ((((z.dv s).pow 2).add (((z.dk s).pow 4).div_const 9)).sub_const (6*a/5)).congr_deriv
    simp only [D,PeriodicSupportProfile.force];ring
  let actual:ℝ→Space:=fun s=>(RadialTurns.state z s,D s,E s,A s)
  let plain:ℝ→Space:=fun s=>(RadialTurns.state z s,0,0,0)
  have da (s:ℝ) : HasDerivAt actual (flow a (actual s)) s :=
    (RadialTurns.state_deriv z s).prodMk ((dD s).prodMk ((dE s).prodMk (dA s)))
  have dp (s:ℝ) : HasDerivAt plain (flow a (plain s)) s := by
    convert! (RadialTurns.state_deriv z s).prodMk ((hasDerivAt_const s (0:ℝ)).prodMk
      ((hasDerivAt_const s (0:ℝ)).prodMk (hasDerivAt_const s (0:ℝ)))) using 1
    simp [flow,plain]
  have st:actual t=plain t:=by simp [actual,plain,D,E,A,PeriodicSupportProfile.force,kt,pt,qt,vt]
  intro s
  have h:=congrArg (fun x:Space=>x.2.1) (congrFun (unique da dp st) s)
  exact sub_eq_zero.mp h

end ClosedSimilarity.CenteredMarker
namespace ClosedSimilarity.BernoulliGeometry

/-- A single exactly calibrated centered inflection of any pure profile
determines the globally parametrized Bernoulli cover, at any scale. -/
theorem bernoulli_of_center_slope_squared (C:ClosedUnitFrenetCurve) {a x₀ y₀ t:ℝ}
    (shape:∀s,C.positionForce s= -a*(-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s))
    (kt:C.positionCurvature t=0) (xt:C.x t=x₀) (yt:C.y t=y₀) (vt:C.v t^2=6*a/5) :
    IsBernoulliCover C a (-a*x₀) (-a*y₀) := by
  let u:=C.lowBendingRecenter x₀ y₀
  have ef:u.positionForce=C.positionForce:=by rw [u.positionForce_eq,C.positionForce_eq];rfl
  have law:∀s,u.positionForce s= -a*u.normalSupport s-0*u.tangentSupport s:=by
    intro s;rw [ef,zero_mul,sub_zero];exact shape s
  let z:=u.centeredSupportProfile law
  have pk:z.p t=0:=by change -(C.x t-x₀)*C.ty t+(C.y t-y₀)*C.tx t=0;simp [xt,yt]
  have qk:z.q t=0:=by change (C.x t-x₀)*C.tx t+(C.y t-y₀)*C.ty t=0;simp [xt,yt]
  have k0:z.k t=0:=by rw [C.positionCurvature_eq] at kt;exact kt
  have h:=CenteredMarker.force_of_center_slope z k0 pk qk vt
  apply (C.bernoulli_of_cubic_oscillator a 0 (-a*x₀) (-a*y₀) ?_ ?_).2
  · intro s
    rw [shape]
    dsimp only [ClosedUnitFrenetCurve.normalSupport]
    ring
  · intro s
    have ff:C.positionForce s=5/18*C.k s^3:=(congrFun ef s).symm.trans ((law s).trans (h s))
    rw [C.positionForce_eq] at ff
    change C.w s+C.k s^3/2=5/18*C.k s^3 at ff
    rw [show deriv C.k=C.v from funext (fun x=>(C.dk x).deriv),(C.dv s).deriv]
    linarith

end ClosedSimilarity.BernoulliGeometry
#print axioms ClosedSimilarity.BernoulliGeometry.bernoulli_of_center_slope_squared
