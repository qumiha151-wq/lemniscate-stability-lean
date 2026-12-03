import SolitonClassification.LocalParameterRigidity
import SolitonClassification.ScalarReconstructionNecessity

noncomputable section
open Set Filter
open scoped Topology
namespace ClosedSimilarity.ScalarReconstruction
set_option backward.isDefEq.respectTransparency false

def curvatureLoad (k : ℝ→ℝ) (s : ℝ) :=
  k s*deriv (deriv (force k)) s-deriv k s*deriv (force k) s+k s^3*force k s

def rateDet (k : ℝ→ℝ) (s : ℝ) :=
  k s^2*deriv (deriv k) s-2*k s*(deriv k s)^2

theorem load_eq {k : ℝ→ℝ} {a b s : ℝ} (eq : scalarAt k a b s) :
    curvatureLoad k s=a*k s^2+b*deriv k s := by
  dsimp only [scalarAt,numerator,supportDerivative] at eq
  dsimp only [curvatureLoad]
  linear_combination eq

/-- Both rates are recovered from curvature derivatives through order five at
one point where the observed determinant is nonzero. -/
theorem rates_from_jet {k : ℝ→ℝ} {a b s : ℝ} (dk : DifferentiableAt ℝ k s)
    (dv : DifferentiableAt ℝ (deriv k) s) (eq : ∀ᶠ r in 𝓝 s,scalarAt k a b r)
    (nz : rateDet k s≠0) :
    a=(curvatureLoad k s*deriv (deriv k) s-deriv (curvatureLoad k) s*deriv k s)/rateDet k s ∧
    b=(k s^2*deriv (curvatureLoad k) s-2*k s*deriv k s*curvatureLoad k s)/rateDet k s := by
  have law : curvatureLoad k=ᶠ[𝓝 s] fun r=>a*k r^2+b*deriv k r := eq.mono fun _ h=>load_eq h
  have dd : HasDerivAt (curvatureLoad k) (a*(2*k s*deriv k s)+b*deriv (deriv k) s) s := by
    have h : HasDerivAt (fun r=>a*k r^2+b*deriv k r)
        (a*(2*k s*deriv k s)+b*deriv (deriv k) s) s := by
      convert! ((dk.hasDerivAt.pow 2).const_mul a).add (dv.hasDerivAt.const_mul b) using 1
      ring
    exact h.congr_of_eventuallyEq law
  rw [law.self_of_nhds,dd.deriv]
  constructor <;> apply (eq_div_iff nz).mpr <;> dsimp only [rateDet] <;> ring

private theorem zero_deriv_off_zero {k : ℝ→ℝ} {x y a b : ℝ}
    (dk : DifferentiableOn ℝ k (Ioo x y)) (dv : DifferentiableOn ℝ (deriv k) (Ioo x y))
    (eq : ∀s∈Ioo x y,scalarAt k a b s) (flat : ∀s∈Ioo x y,rateDet k s=0)
    {s : ℝ} (hs : s∈Ioo x y) (nz : k s≠0) : deriv k s=0 := by
  have cont:=((dk s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).continuousAt
  have reg : ∀ᶠ t in 𝓝 s,t∈Ioo x y ∧ k t≠0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hs,cont.eventually_ne nz] with z hz ne
    exact ⟨hz,ne⟩
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp reg
  let I:=Metric.ball s r
  have mid : s∈I := Metric.mem_ball_self hr
  have here (t : ℝ) (ht : t∈I) : t∈Ioo x y ∧ k t≠0 := ball ht
  let g:=fun t=>deriv k t/k t^2
  have dg (t : ℝ) (ht : t∈I) : HasDerivAt g 0 t := by
    obtain ⟨h,kn⟩:=here t ht
    have d:=((dk t h).differentiableAt (isOpen_Ioo.mem_nhds h)).hasDerivAt
    have d2:=((dv t h).differentiableAt (isOpen_Ioo.mem_nhds h)).hasDerivAt
    have num : deriv (deriv k) t*k t^2-(2*k t*deriv k t)*deriv k t=0 := by
      have e:=flat t h
      dsimp only [rateDet] at e
      linear_combination e
    have z:=d2.div (d.pow 2) (pow_ne_zero 2 kn)
    convert! z using 1
    symm
    apply div_eq_zero_iff.mpr (Or.inl ?_)
    simp only [Pi.pow_apply]
    linear_combination num
  have fixed (t : ℝ) (ht : t∈I) : g t=g s :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s r).isPreconnected
      (fun w hw=>(dg w hw).differentiableAt.differentiableWithinAt) (fun w hw=>(dg w hw).deriv) ht mid
  have rate (t : ℝ) (ht : t∈I) : HasDerivAt k (g s*k t^2) t := by
    have h:=here t ht
    have e:=fixed t ht
    change deriv k t/k t^2=g s at e
    rw [← (div_eq_iff (pow_ne_zero _ h.2)).mp e]
    exact ((dk t h.1).differentiableAt (isOpen_Ioo.mem_nhds h.1)).hasDerivAt
  exact flat_of_riccati_on_open Metric.isOpen_ball rate (fun t ht=>eq t (here t ht).1) s mid

/-- Every interval with nonconstant physical curvature contains a point at
which both rates can be read from the one-point jet. -/
theorem exists_rateDet_ne_zero {k : ℝ→ℝ} {x y a b : ℝ}
    (dk : DifferentiableOn ℝ k (Ioo x y)) (dv : DifferentiableOn ℝ (deriv k) (Ioo x y))
    (eq : ∀s∈Ioo x y,scalarAt k a b s) (non : ∃s∈Ioo x y,∃t∈Ioo x y,k s≠k t) :
    ∃s∈Ioo x y,rateDet k s≠0 := by
  by_contra! flat
  have off {s : ℝ} (hs : s∈Ioo x y) (kn : k s≠0) : deriv k s=0 :=
    zero_deriv_off_zero dk dv eq flat hs kn
  have dsq (s : ℝ) (hs : s∈Ioo x y) : HasDerivAt (fun t=>k t^2) 0 s := by
    have z:=((dk s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt.pow 2
    convert! z using 1
    by_cases kn : k s=0
    · simp [kn]
    · simp [off hs kn]
  have equalSq (s : ℝ) (hs : s∈Ioo x y) (t : ℝ) (ht : t∈Ioo x y) : k s^2=k t^2 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo x y).isPreconnected
      (fun w hw=>(dsq w hw).differentiableAt.differentiableWithinAt) (fun w hw=>(dsq w hw).deriv) hs ht
  obtain ⟨s,hs,t,ht,ne⟩:=non
  have notzero (w : ℝ) (hw : w∈Ioo x y) : k w≠0 := by
    intro z
    have e:=equalSq s hs w hw
    have f:=equalSq t ht w hw
    rw [z,zero_pow (by decide : (2:ℕ)≠0)] at e f
    exact ne ((sq_eq_zero_iff.mp e).trans (sq_eq_zero_iff.mp f).symm)
  exact ne (isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo x y).isPreconnected
    dk (fun w hw=>off hw (notzero w hw)) hs ht)

#print axioms rates_from_jet
#print axioms exists_rateDet_ne_zero

theorem physical_rates_from_arc {a b L x y : ℝ} (u : PeriodicSupportProfile a b L)
    (non : ∃s∈Ioo x y,∃t∈Ioo x y,u.k s≠u.k t) :
    ∃s∈Ioo x y,rateDet u.k s≠0 ∧
      a=(curvatureLoad u.k s*deriv (deriv u.k) s-deriv (curvatureLoad u.k) s*deriv u.k s)/rateDet u.k s ∧
      b=(u.k s^2*deriv (curvatureLoad u.k) s-2*u.k s*deriv u.k s*curvatureLoad u.k s)/rateDet u.k s := by
  have d (s : ℝ) := (u.dk s).differentiableAt
  have dv (s : ℝ) : DifferentiableAt ℝ (deriv u.k) s := by
    rw [show deriv u.k=u.v from funext fun t=>(u.dk t).deriv]
    exact (u.dv s).differentiableAt
  have h:=scalarEquation_of_periodicSupportProfile u
  obtain ⟨s,hs,nz⟩:=exists_rateDet_ne_zero
    (fun s _=>(d s).differentiableWithinAt) (fun s _=>(dv s).differentiableWithinAt) (fun s _=>h s) non
  exact ⟨s,hs,nz,rates_from_jet (d s) (dv s) (Eventually.of_forall h) nz⟩

theorem physical_support_at_measurement {a b L : ℝ} (u : PeriodicSupportProfile a b L)
    (s : ℝ) (kn : u.k s≠0) (rates : a^2+b^2≠0) :
    u.p s=(-a*force u.k s-b*(deriv (force u.k) s+b)/u.k s)/(a^2+b^2) ∧
    u.q s=(-b*force u.k s+a*(deriv (force u.k) s+b)/u.k s)/(a^2+b^2) := by
  have df:=(force_hasDerivAt_of_profile u s).deriv
  dsimp only [profileSupportH] at df
  rw [df,force_eq_profileForce u]
  dsimp only [PeriodicSupportProfile.force]
  constructor <;> field_simp [kn,rates] <;> ring

#print axioms physical_rates_from_arc
#print axioms physical_support_at_measurement
end ClosedSimilarity.ScalarReconstruction
