import Migration.RestartGaugeComplex
import Migration.RestartDuhamelMatchedCurve

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.NativeGauge
open Flow GeometricRate PhysicalModes PhysicalModes.SmoothSlab

/-- A zero-mean, uniform-arclength elastic immersion and a real tangent angle
on a native time slab. The clock derivative and the lifted angle specify the
coordinates; the nonlinear primitive and the Fourier equation are derived. -/
structure GaugedLaunch {h:ℝ} (c:SmoothSlab h) (hh:0<h) where
  J : Set ℝ
  D : SmoothPeriodicImmersion J
  flow : D.HasElasticNormalVelocity
  uniform : Uniform D
  period_eq : D.period=Field.period
  θ : ℝ→ℝ→ℝ
  lift : ∀r∈J,∀s,tangent (D.position r) s=direction (θ r s)
  clock : ℝ→ℝ
  inside : ∀t∈Ioo 0 h,clock t∈J
  values : ∀t∈Ioo 0 h,c.extend hh t=fun s=>(θ (clock t) s:ℂ)
  angleTime : ∀t∈Ioo 0 h,∀s,DifferentiableAt ℝ (fun r=>θ r s) (clock t)
  angleSpace : ∀t∈Ioo 0 h,ContDiff ℝ 4 (θ (clock t))
  clockRate : ∀t∈Ioo 0 h,HasDerivAt clock ((radius D (clock t))^4) t
  zeroTangential : ∀t∈Ioo 0 h,mean D (D.frameTangential (clock t))=0

namespace GaugedLaunch
variable {h:ℝ} {hh:0<h} {c:SmoothSlab h} (G:GaugedLaunch c hh)

private theorem cast_fields {t:ℝ} (ht:t∈Ioo 0 h) :
    deriv (c.extend hh t)=(fun y=>(turn G.D (G.clock t) y:ℂ)) ∧
    deriv (deriv (c.extend hh t))=(fun y=>(bend G.D (G.clock t) y:ℂ)) := by
  obtain ⟨v,w⟩:=lifted_jets G.D G.uniform (G.inside t ht) _ (G.angleSpace t ht)
    (G.lift _ (G.inside t ht))
  rw [G.values t ht,v,w]
  let f:=G.θ (G.clock t)
  have sm:ContDiff ℝ 4 f:=G.angleSpace t ht
  have one:deriv (fun y=>(f y:ℂ))=(fun y=>((iteratedDeriv 1 f y:ℝ):ℂ)) := by
    funext y
    simpa only [iteratedDeriv_one] using (sm.differentiable (by decide) y).hasDerivAt.ofReal_comp.deriv
  refine ⟨one,?_⟩
  change deriv (deriv (fun y=>(f y:ℂ)))=(fun y=>((iteratedDeriv 2 f y:ℝ):ℂ))
  rw [one]
  funext y
  rw [show iteratedDeriv 2 f=deriv (iteratedDeriv 1 f) from iteratedDeriv_succ]
  exact (sm.differentiable_iteratedDeriv 1 (by decide) y).hasDerivAt.ofReal_comp.deriv

private theorem continuous_rhs : ContinuousOn (fun z:ℝ×ℝ=>angularNonlinearity
    (c.extend hh z.1) (fun s=>(primitive G.D (G.clock z.1) s:ℂ)) z.2)
    (Ioo 0 h ×ˢ Icc 0 period) := by
  let D:=G.D
  let Ω:=G.J ×ˢ (univ:Set ℝ)
  have r₀:ContinuousOn (radius D) G.J := (show ContDiffOn ℝ ∞ (radius D) G.J from
    joint_smooth_time_slice D.speed_joint_smooth 0).continuousOn
  have r:ContinuousOn (fun z:ℝ×ℝ=>radius D z.1) Ω :=
    r₀.comp (s:=Ω) continuous_fst.continuousOn (fun _ hz=>hz.1)
  have A:ContinuousOn (fun z:ℝ×ℝ=>D.frameTangential z.1 z.2) Ω :=
    (D.velocity_joint_smooth.inner ℝ D.tangent_joint_smooth).continuousOn
  have v:ContinuousOn (fun z:ℝ×ℝ=>turn D z.1 z.2) Ω := r.mul D.curvature_joint_smooth.continuousOn
  have w:ContinuousOn (fun z:ℝ×ℝ=>bend D z.1 z.2) Ω := (r.pow 2).mul D.curvatureGradient_joint_smooth.continuousOn
  have p:ContinuousOn (fun z:ℝ×ℝ=>primitive D z.1 z.2) Ω := ((r.pow 3).mul A).add (v.mul w)
  have vc:=Complex.continuous_ofReal.comp_continuousOn v
  have wc:=Complex.continuous_ofReal.comp_continuousOn w
  have pc:=Complex.continuous_ofReal.comp_continuousOn p
  have rhs:ContinuousOn (fun z:ℝ×ℝ=> -(5/2:ℂ)*(turn D z.1 z.2:ℂ)^2*(bend D z.1 z.2:ℂ)+
    (turn D z.1 z.2:ℂ)*(primitive D z.1 z.2:ℂ)) Ω :=
    ((continuousOn_const.mul (vc.pow 2)).mul wc).add (vc.mul pc)
  have clk:ContinuousOn G.clock (Ioo 0 h):=fun t ht=>(G.clockRate t ht).continuousAt.continuousWithinAt
  have mapc:ContinuousOn (fun z:ℝ×ℝ=>(G.clock z.1,z.2)) (Ioo 0 h ×ˢ Icc 0 period) :=
    (clk.comp continuous_fst.continuousOn (fun _ hz=>hz.1)).prodMk continuous_snd.continuousOn
  apply (rhs.comp mapc (fun z hz=>⟨G.inside _ hz.1,mem_univ _⟩)).congr
  intro z hz
  obtain ⟨one,two⟩:=G.cast_fields hz.1
  simp only [Function.comp_apply,angularNonlinearity,D]
  rw [two,one]

/-- The classical angular field of the actual immersion has its Picard
identity, with no separate assumptions on the primitive or nonlinearity. -/
theorem fixed (G:GaugedLaunch c hh) : picard hh (c.initialData hh) c.spectrum=c.spectrum := by
  apply c.fixed_from_elastic_curve hh G.D G.flow G.θ G.lift G.clock
    (fun t=>radius G.D (G.clock t)) (fun t=>primitive G.D (G.clock t)) G.inside G.values
    G.angleTime G.angleSpace (fun t ht=>G.uniform _ (G.inside t ht)) G.clockRate
  · intro t ht s
    obtain ⟨v,w⟩:=lifted_jets G.D G.uniform (G.inside t ht) _ (G.angleSpace t ht)
      (G.lift _ (G.inside t ht))
    rw [primitive,v,w,add_sub_cancel_right,drift]
    exact (eq_div_iff (pow_ne_zero 3 (radius_pos G.D (G.inside t ht)).ne')).mpr (mul_comm ..)
  · intro t ht
    rw [G.values t ht]
    exact (complex_primitive G.D G.flow G.uniform G.period_eq (G.inside t ht) _
      (G.angleSpace t ht) (G.lift _ (G.inside t ht)) (G.zeroTangential t ht)).1
  · intro t ht
    exact (complex_primitive G.D G.flow G.uniform G.period_eq (G.inside t ht) _
      (G.angleSpace t ht) (G.lift _ (G.inside t ht)) (G.zeroTangential t ht)).2
  · exact G.continuous_rhs

end GaugedLaunch
end MigrationGeometry.RestartDuhamel.NativeGauge
#print axioms MigrationGeometry.RestartDuhamel.NativeGauge.GaugedLaunch.fixed
