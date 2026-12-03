import SolitonClassification.ScalarParameterUniqueness
import SolitonClassification.OneSignCurvature

noncomputable section
open Set Filter
open scoped Topology
namespace ClosedSimilarity.ScalarReconstruction
set_option backward.isDefEq.respectTransparency false

def scalarAt (k : ℝ→ℝ) (a b s : ℝ) : Prop :=
  k s*deriv (deriv (force k)) s-deriv k s*numerator k b s=k s^2*supportDerivative k a s

private theorem near_eq {U : Set ℝ} (op : IsOpen U) {s : ℝ} (hs : s∈U)
    {f g : ℝ→ℝ} (h : ∀x∈U,f x=g x) : f=ᶠ[𝓝 s] g := by
  filter_upwards [op.mem_nhds hs] with x hx
  exact h x hx

private theorem rates_eq {f g : ℝ→ℝ} {f' g' s : ℝ} (df : HasDerivAt f f' s)
    (dg : HasDerivAt g g' s) (eq : f=ᶠ[𝓝 s] g) : f'=g' :=
  df.unique (dg.congr_of_eventuallyEq eq)

/-- The similarity ODE excludes a nonconstant Riccati curvature germ. -/
theorem flat_of_riccati_on_open {k : ℝ→ℝ} {U : Set ℝ} (op : IsOpen U) {a b cRate : ℝ}
    (dk : ∀s∈U,HasDerivAt k (cRate*k s^2) s) (eq : ∀s∈U,scalarAt k a b s) :
    ∀s∈U,deriv k s=0 := by
  let H:=2*cRate^2+1/2
  let G:=H*(1+9*cRate^2)
  have hG : 0<G := by dsimp [G,H]; positivity
  have d2 (s : ℝ) (hs : s∈U) : HasDerivAt (deriv k) (2*cRate^2*k s^3) s := by
    have z : HasDerivAt (fun x=>cRate*k x^2) (2*cRate^2*k s^3) s := by
      convert! ((dk s hs).pow 2).const_mul cRate using 1
      ring
    exact z.congr_of_eventuallyEq (near_eq op hs fun t ht=>(dk t ht).deriv)
  have f0 (s : ℝ) (hs : s∈U) : force k s=H*k s^3 := by
    dsimp only [force,H]
    rw [(d2 s hs).deriv]
    ring
  have df (s : ℝ) (hs : s∈U) : HasDerivAt (force k) (3*H*cRate*k s^4) s := by
    have z : HasDerivAt (fun x=>H*k x^3) (3*H*cRate*k s^4) s := by
      convert! ((dk s hs).pow 3).const_mul H using 1
      ring
    exact z.congr_of_eventuallyEq (near_eq op hs f0)
  have ddf (s : ℝ) (hs : s∈U) : HasDerivAt (deriv (force k)) (12*H*cRate^2*k s^5) s := by
    have z : HasDerivAt (fun x=>(3*H*cRate)*k x^4) (12*H*cRate^2*k s^5) s := by
      convert! ((dk s hs).pow 4).const_mul (3*H*cRate) using 1
      ring
    exact z.congr_of_eventuallyEq (near_eq op hs fun t ht=>(df t ht).deriv)
  have residual (s : ℝ) (hs : s∈U) : G*k s^6=(a+cRate*b)*k s^2 := by
    have e:=eq s hs
    dsimp only [scalarAt,numerator,supportDerivative] at e
    rw [(ddf s hs).deriv,(df s hs).deriv,(dk s hs).deriv,f0 s hs] at e
    dsimp only [G]
    linear_combination e
  intro s hs
  rw [(dk s hs).deriv]
  by_cases zero : k s=0
  · simp [zero]
  have dz:=rates_eq (((dk s hs).pow 6).const_mul G)
    (((dk s hs).pow 2).const_mul (a+cRate*b)) (near_eq op hs residual)
  have prod : (4*G*k s^6)*(cRate*k s^2)=0 := by
    linear_combination k s*dz-2*(cRate*k s^2)*residual s hs
  exact (mul_eq_zero.mp prod).resolve_left (by positivity)

/-- The curvature on one arbitrary nonconstant open interval fixes both
similarity rates. No periodicity or complete-trajectory hypothesis enters. -/
theorem parameters_unique_on_interval {k : ℝ→ℝ} {x y a b A B : ℝ}
    (reg : DifferentiableOn ℝ k (Ioo x y)) (non : ∃s∈Ioo x y,∃t∈Ioo x y,k s≠k t)
    (h : ∀s∈Ioo x y,scalarAt k a b s) (g : ∀s∈Ioo x y,scalarAt k A B s) :
    a=A ∧ b=B := by
  have balance (s : ℝ) (hs : s∈Ioo x y) : (a-A)*k s^2+(b-B)*deriv k s=0 := by
    have f:=h s hs
    have e:=g s hs
    dsimp only [scalarAt,numerator,supportDerivative] at f e
    linear_combination e-f
  obtain ⟨s,hs,t,ht,ne⟩:=non
  have nz : ∃w∈Ioo x y,k w≠0 := by
    by_cases z : k s=0
    · exact ⟨t,ht,fun q=>ne (z.trans q.symm)⟩
    · exact ⟨s,hs,z⟩
  have be : b=B := by
    by_contra neq
    have den:=sub_ne_zero.mpr neq
    let cRate:= -(a-A)/(b-B)
    have rate (r : ℝ) (hr : r∈Ioo x y) : HasDerivAt k (cRate*k r^2) r := by
      have cf:=(reg r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
      have value : cRate*k r^2=deriv k r := by
        dsimp [cRate]
        field_simp [den]
        linear_combination -balance r hr
      rw [value]
      exact cf.hasDerivAt
    have flat:=flat_of_riccati_on_open isOpen_Ioo rate h
    exact ne (isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo x y).isPreconnected reg flat hs ht)
  rw [be]
  obtain ⟨w,hw,wn⟩:=nz
  have zz:=balance w hw
  rw [be,sub_self,zero_mul,add_zero] at zz
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_right (pow_ne_zero _ wn)),rfl⟩

#print axioms flat_of_riccati_on_open
#print axioms parameters_unique_on_interval
end ClosedSimilarity.ScalarReconstruction
