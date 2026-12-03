import Migration.PhysicalRestart

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {I J : Set ℝ}

/-- A chart for measuring the normal variation at one physical observation
time. Its material label map is fixed in physical time. -/
structure NormalObservation (I : Set ℝ) (B : ℝ→SmoothPeriodicImmersion J) (r t : ℝ) where
  C : SmoothPeriodicImmersion I
  D : ℝ→SmoothPeriodicImmersion J
  Z : ℝ→ℝ→ℝ
  label : ℝ→ℝ→ℝ
  path : C.IsNormalPath Z
  smooth : SmoothLaunchFamily I D
  flow : ∀a∈I,(D a).IsNormalFEF
  central : label r=id
  diff : ∀u,DifferentiableAt ℝ (fun a=>label a u) r
  labels : ∀a∈I,∀v∈J,∀u,(D a).position v u=(B a).position v (label a u)
  registered : ∀a∈I,C.position a=(D a).position t
  materialPeriod : (D r).period=(B r).period
  observationPeriod : (D r).period=C.period

def NormalObservation.form {B : ℝ→SmoothPeriodicImmersion J} {r t : ℝ}
    (o : NormalObservation I B r t) : ℝ :=
  let γ:=o.C.position r
  let z:=o.Z r
  let S:=scalarArcJet γ z
  ∫u in (0:ℝ)..o.C.period,NormalJacobi.reducedForm (curvature γ u) (curvatureGradient γ u)
    (z u) (S 1 u) (S 2 u)*speed γ u

theorem NormalObservation.energy_hasDerivAt {B : ℝ→SmoothPeriodicImmersion J} {r t : ℝ}
    (o : NormalObservation I B r t) (sb : SmoothLaunchFamily I B) (hr : r∈I) (ht : t∈J) :
    HasDerivAt (physicalLaunchEnergy B r) o.form t :=
  o.C.physicalLaunchEnergy_relabel_hasDerivAt B o.D o.path sb o.smooth o.flow hr ht
    o.central o.diff o.labels o.registered o.materialPeriod o.observationPeriod

/-- Restrict the physical time domain while retaining exactly the same
material positions, parameter period and energy. -/
def restrictJacobiTime (c : SmoothPeriodicImmersion J) {K : Set ℝ}
    (op : IsOpen K) (sub : K⊆J) : SmoothPeriodicImmersion K where
  time_open:=op
  period:=c.period
  period_pos:=c.period_pos
  position:=c.position
  joint_smooth:=c.joint_smooth.mono fun _ h=>⟨sub h.1,h.2⟩
  periodic:=fun t h=>c.periodic t (sub h)
  immersion:=fun t h=>c.immersion t (sub h)

/-- Positive-age charts can shrink in both parameters when their
observation time approaches the moving launch diagonal. -/
structure InteriorObservation (B : ℝ→SmoothPeriodicImmersion J) (r t : ℝ) where
  launchDomain : Set ℝ
  timeDomain : Set ℝ
  timeOpen : IsOpen timeDomain
  timeSubset : timeDomain⊆J
  launchMem : r∈launchDomain
  timeMem : t∈timeDomain
  chart : NormalObservation launchDomain (fun a=>(B a).restrictJacobiTime timeOpen timeSubset) r t
  smooth : SmoothLaunchFamily launchDomain (fun a=>(B a).restrictJacobiTime timeOpen timeSubset)

private theorem exp_growth_of_rate {E R : ℝ→ℝ} {a b K : ℝ} (ab : a≤b)
    (cont : ContinuousOn E (Icc a b))
    (rate : ∀t∈Ioo a b,HasDerivAt E (R t) t) (bound : ∀t∈Ioo a b,R t≤K*E t) :
    E b≤E a*Real.exp (K*(b-a)) := by
  let Q:=fun t=>Real.exp (-K*(t-a))
  let H:=fun t=>E t*Q t
  have dq (t : ℝ) : HasDerivAt Q (Q t*(-K)) t := by
    apply ((((hasDerivAt_id t).sub_const a).const_mul (-K)).exp).congr_deriv
    change Real.exp (-K*(t-a))*(-K*1)=Real.exp (-K*(t-a))*(-K)
    ring
  have dh (t : ℝ) (h : t∈Ioo a b) : HasDerivAt H (R t*Q t+E t*(Q t*(-K))) t :=
    (rate t h).mul (dq t)
  have anti : AntitoneOn H (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact cont.mul (fun t _=>(dq t).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun t h=>(dh t h).differentiableAt.differentiableWithinAt
    · intro t h
      rw [interior_Icc] at h
      rw [(dh t h).deriv]
      have k:=mul_le_mul_of_nonneg_right (bound t h) (Real.exp_pos (-K*(t-a))).le
      change R t*Q t≤K*E t*Q t at k
      linarith only [k]
  have h:=anti (show a∈Icc a b from ⟨le_rfl,ab⟩) (show b∈Icc a b from ⟨ab,le_rfl⟩) ab
  dsimp only [H,Q] at h
  rw [sub_self,mul_zero,Real.exp_zero,mul_one,neg_mul,Real.exp_neg,←div_eq_mul_inv] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

/-- From a geometric spectral bound on every observation slice, the physical
normal L² norm on the original trajectory grows by at most exp(K times the
physical slab width). Zero initial norm and zero-width slabs are included. -/
theorem physicalLaunchNorm_growth (B : ℝ→SmoothPeriodicImmersion J)
    {r a b K : ℝ} (ab : a≤b) (cont : ContinuousOn (physicalLaunchEnergy B r) (Icc a b))
    (o : ∀t, t∈Ioo a b→InteriorObservation B r t)
    (spectral : ∀t,∀h : t∈Ioo a b,(o t h).chart.form≤2*K*physicalLaunchEnergy B r t) :
    Real.sqrt (2*physicalLaunchEnergy B r b) ≤
      Real.sqrt (2*physicalLaunchEnergy B r a)*Real.exp (K*(b-a)) := by
  let E:=physicalLaunchEnergy B r
  let R:=fun t=>deriv E t
  have rate (t : ℝ) (h : t∈Ioo a b) : HasDerivAt E (o t h).chart.form t :=
    (o t h).chart.energy_hasDerivAt (o t h).smooth (o t h).launchMem (o t h).timeMem
  have sh:=exp_growth_of_rate (E:=E) (R:=R) (K:=2*K) ab cont
    (fun t h=>(rate t h).differentiableAt.hasDerivAt)
    (fun t h=>by change deriv E t≤_; rw [(rate t h).deriv]; exact spectral t h)
  have pos (t : ℝ) : 0≤E t := by
    apply intervalIntegral.integral_nonneg (B r).period_pos.le
    intro u _
    change 0≤(launchNormal B r t u)^2/2*‖deriv ((B r).position t) u‖
    positivity
  have id : Real.exp (2*K*(b-a)) = (Real.exp (K*(b-a)))^2 := by
    rw [←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [id] at sh
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (pos b)),mul_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num) (pos a))]
  linarith only [sh]

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.physicalLaunchNorm_growth
