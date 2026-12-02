import SolitonClassification.ComplexStressUniqueness
import SolitonClassification.OneSignCurvature
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open Complex Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.ComplexStress

def physicalState {a b L : ℝ} (p : PeriodicSupportProfile a b L) (s : ℝ) : State :=
  ![(p.k s:ℂ),(p.v s:ℂ),((-(a*p.p s)-b*p.q s:ℝ):ℂ),((a*p.q s-b*p.p s:ℝ):ℂ)]

@[simp] theorem physical_curvature {a b L : ℝ} (p : PeriodicSupportProfile a b L) (s : ℝ) :
    physicalState p s 0=(p.k s:ℂ) := rfl

theorem physical_state_deriv {a b L : ℝ} (p : PeriodicSupportProfile a b L) (s : ℝ) :
    HasDerivAt (physicalState p) (field a b (physicalState p s)) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (p.dk s).ofReal_comp
  · apply (p.dv s).ofReal_comp.congr_deriv
    change _=((-(a*p.p s)-b*p.q s:ℝ):ℂ)-(p.k s:ℂ)^3/2
    push_cast
    ring
  · apply ((((p.dp s).const_mul a).neg.sub ((p.dq s).const_mul b)).ofReal_comp).congr_deriv
    change _=(p.k s:ℂ)*((a*p.q s-b*p.p s:ℝ):ℂ)-(b:ℂ)
    push_cast
    ring
  · apply ((((p.dq s).const_mul a).sub ((p.dp s).const_mul b)).ofReal_comp).congr_deriv
    change _=(a:ℂ)-(p.k s:ℂ)*((-(a*p.p s)-b*p.q s:ℝ):ℂ)
    push_cast
    ring

theorem real_restriction_deriv {a b : ℂ} {Y : ℂ→State} {s : ℝ}
    (d : HasDerivAt Y (field a b (Y (s:ℂ))) (s:ℂ)) :
    HasDerivAt (fun t:ℝ=>Y (t:ℂ)) (field a b (Y (s:ℂ))) s := by
  simpa [Function.comp_def] using d.scomp s (Complex.ofRealCLM.hasDerivAt (x:=s))

theorem physical_germ {a b L : ℝ} (p : PeriodicSupportProfile a b L) {Y : ℂ→State} {s : ℝ}
    (law : ∀ᶠ z in 𝓝 (s:ℂ),HasDerivAt Y (field a b (Y z)) z)
    (init : Y (s:ℂ)=physicalState p s) :
    (fun t:ℝ=>Y (t:ℂ))=ᶠ[𝓝 s] physicalState p :=
  real_germ_unique ((Complex.continuous_ofReal.continuousAt.tendsto.eventually law).mono
    (fun _ h=>real_restriction_deriv h)) (Eventually.of_forall (physical_state_deriv p)) init

/-- Every global complex solution starting on the physical state agrees
throughout the real axis, including after zeros of curvature. -/
theorem entire_agrees_physical {a b L : ℝ} (p : PeriodicSupportProfile a b L) {Y : ℂ→State}
    (law : ∀z,HasDerivAt Y (field a b (Y z)) z) {s : ℝ} (init : Y (s:ℂ)=physicalState p s) :
    ∀t : ℝ,Y (t:ℂ)=physicalState p t := by
  let A:={t : ℝ | Y (t:ℂ)=physicalState p t}
  have op : IsOpen A := isOpen_iff_eventually.mpr (fun t ht=>
    physical_germ p (Eventually.of_forall law) ht)
  have cl : IsClosed A := isClosed_eq
    (continuous_iff_continuousAt.mpr (fun t=>(real_restriction_deriv (law (t:ℂ))).continuousAt))
    (continuous_iff_continuousAt.mpr (fun t=>(physical_state_deriv p t).continuousAt))
  have full : A=univ := IsClopen.eq_univ ⟨cl,op⟩ ⟨s,init⟩
  intro t
  exact show t∈A from full ▸ mem_univ t

end ClosedSimilarity.ComplexStress

