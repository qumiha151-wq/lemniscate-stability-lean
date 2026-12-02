import LengthGrowth.ActualFlow.CurvatureRayleighTest

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow.RectangularSpectrum

private theorem quadratic_deriv (a b c x:ℝ) :
    HasDerivAt (fun t:ℝ=>a+b*t+c*t^2) (b+2*c*x) x := by
  convert! (((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add
    (((hasDerivAt_id x).pow 2).const_mul c)) using 1
  simp only [id_eq]
  ring

private theorem quadratic_density_hessian (k a b c d p : ℝ) :
    deriv (deriv (fun t:ℝ=>(k+a*t+b*t^2)^2*(1+c*t+d*t^2)^p/2)) 0 =
    (2*a^2+4*k*b+4*k*a*p*c+k^2*p*(p-1)*c^2+2*k^2*p*d)/2 := by
  let X := fun t:ℝ=>k+a*t+b*t^2
  let Y := fun t:ℝ=>1+c*t+d*t^2
  let A := fun t:ℝ=>a+2*b*t
  let C := fun t:ℝ=>c+2*d*t
  let f := fun t:ℝ=>(X t)^2*(Y t)^p/2
  let g := fun t:ℝ=>(2*X t*A t*(Y t)^p+(X t)^2*(p*(Y t)^(p-1)*C t))/2
  have dx (t:ℝ) : HasDerivAt X (A t) t := quadratic_deriv .. 
  have dy (t:ℝ) : HasDerivAt Y (C t) t := quadratic_deriv ..
  have y0 : Y 0=1 := by simp [Y]
  have x0 : X 0=k := by simp [X]
  have a0 : A 0=a := by simp [A]
  have c0 : C 0=c := by simp [C]
  have pos : 0<Y 0 := by rw [y0]; norm_num
  have eqn : deriv f =ᶠ[𝓝 0] g := by
    filter_upwards [((dy 0).continuousAt.eventually (Ioi_mem_nhds pos))] with t ht
    have z := (((dx t).pow 2).mul ((dy t).rpow_const (p:=p) (Or.inl (show 0<Y t from ht).ne'))).div_const 2
    rw [show deriv f t = _ from z.deriv]
    dsimp only [g]
    simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat,Pi.pow_apply]
    ring
  have da : HasDerivAt A (2*b) 0 := by
    convert! (hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id (0:ℝ)).const_mul (2*b)) using 1
    ring
  have dc : HasDerivAt C (2*d) 0 := by
    convert! (hasDerivAt_const (0:ℝ) c).add ((hasDerivAt_id (0:ℝ)).const_mul (2*d)) using 1
    ring
  have y₁ := (dy 0).rpow_const (p:=p) (Or.inl pos.ne')
  have y₂ := (dy 0).rpow_const (p:=p-1) (Or.inl pos.ne')
  have dg := (((((dx 0).const_mul 2).mul da).mul y₁).add
    (((dx 0).pow 2).mul ((y₂.const_mul p).mul dc))).div_const 2
  change HasDerivAt g _ 0 at dg
  change deriv (deriv f) 0=_
  rw [eqn.deriv_eq,dg.deriv]
  simp only [Pi.mul_apply,Pi.pow_apply,x0,y0,a0,c0,Real.one_rpow]
  ring

/-- Half the squared curvature times arclength of the affine normal graph
γ+εvN relative to the original arclength. The inputs are k,k',v,v',v''. -/
def normalGraphDensity (k j v p q ε : ℝ) : ℝ :=
  (k+(q-2*k^2*v)*ε+(k^3*v^2-k*v*q+j*v*p+2*k*p^2)*ε^2)^2*
    (1+(-2*k*v)*ε+(k^2*v^2+p^2)*ε^2)^(-(5/2):ℝ)/2

theorem normalGraphDensity_second (k j v p q : ℝ) :
    deriv (deriv (normalGraphDensity k j v p q)) 0 =
      q^2+4*k^2*v*q+k^4*v^2+2*k*j*v*p+(3/2:ℝ)*k^2*p^2 := by
  unfold normalGraphDensity
  rw [quadratic_density_hessian]
  ring

/-- The true second variation in the curvature normal direction of an affine
normal graph, evaluated at the original arclength curvature. -/
def curvatureEnergyHessian (k:ℝ→ℝ) (P:ℝ) : ℝ :=
  ∫ x in 0..P, deriv (deriv (normalGraphDensity (k x) (deriv k x)
    (k x) (deriv k x) (deriv (deriv k) x))) 0

theorem curvature_energy_hessian_residual {k:ℝ→ℝ} {P:ℝ} (sm:ContDiff ℝ ∞ k)
    (per:Function.Periodic k P) :
    curvatureEnergyHessian k P=-(2/5:ℝ)*(∫ x in 0..P,stressSquare k x*k x^2) +
      (∫ x in 0..P,forceResidual k x^2)+(17/10:ℝ)*(∫ x in 0..P,k x^3*forceResidual k x) := by
  let j := deriv k
  let l := deriv j
  have cj : ContDiff ℝ ∞ j := (contDiff_infty_iff_deriv.mp sm).2
  have cl : ContDiff ℝ ∞ l := (contDiff_infty_iff_deriv.mp cj).2
  have pj := actual_deriv_periodic per (sm.differentiable (by simp))
  let f := fun x => k x^3*j x
  let g := fun x => 3*k x^2*(j x)^2+k x^3*l x
  have dg (x:ℝ) : HasDerivAt f (g x) x := by
    convert! (((sm.differentiable (by simp) x).hasDerivAt.pow 3).mul
      (cj.differentiable (by simp) x).hasDerivAt) using 1
    dsimp [g,j,l]
    ring
  have cg : Continuous g := ((continuous_const.mul (sm.continuous.pow 2)).mul
    (cj.continuous.pow 2)).add ((sm.continuous.pow 3).mul cl.continuous)
  have zero := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=P)
    (fun x _ => dg x) (cg.intervalIntegrable ..)
  have ep : f P=f 0 := by
    dsimp [f,j]
    rw [show k P=k 0 by simpa using per 0,show deriv k P=deriv k 0 by simpa using pj 0]
  rw [ep,sub_self] at zero
  let Q := fun x => jacobiDensity (k x) (j x) (l x) (k x) (j x) (l x)
  have cQ : Continuous Q := by dsimp only [Q,jacobiDensity]; fun_prop
  have cF : Continuous (forceResidual k) := cl.continuous.add ((sm.continuous.pow 3).div_const 2)
  let Z := fun x => k x^3*forceResidual k x
  have cZ : Continuous Z := (sm.continuous.pow 3).mul cF
  have eqn : curvatureEnergyHessian k P = ∫x in 0..P,Q x-Z x+g x := by
    apply intervalIntegral.integral_congr
    intro x _
    change deriv (deriv (normalGraphDensity (k x) (deriv k x) (k x)
      (deriv k x) (deriv (deriv k) x))) 0=Q x-Z x+g x
    rw [normalGraphDensity_second]
    dsimp only [Q,Z,jacobiDensity,g,forceResidual,j,l]
    ring
  rw [eqn,intervalIntegral.integral_add (f:=fun x=>Q x-Z x) (g:=g)
    ((cQ.sub cZ).intervalIntegrable ..) (cg.intervalIntegrable ..),
    intervalIntegral.integral_sub (f:=Q) (g:=Z) (cQ.intervalIntegrable ..) (cZ.intervalIntegrable ..),zero,add_zero]
  change curvatureForm k P-(∫x in 0..P,k x^3*forceResidual k x)=_
  rw [curvature_form_residual sm per]
  ring

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.normalGraphDensity_second
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.curvature_energy_hessian_residual
