import LengthGrowth.ActualFlow.RadialGeometricEvolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Filter Topology
open scoped ContDiff ComplexConjugate
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener.Coefficients

def age (r₀ t : ℝ) := Real.log (1+(2/r₀^4)*t)/2
def referenceRadius (r₀ t : ℝ) := r₀*Real.exp (age r₀ t/2)

@[simp] theorem age_zero (r₀ : ℝ) : age r₀ 0=0 := by simp [age]
@[simp] theorem reference_zero (r₀ : ℝ) : referenceRadius r₀ 0=r₀ := by simp [referenceRadius]
theorem reference_pos {r₀ : ℝ} (hr : 0<r₀) (t : ℝ) : 0<referenceRadius r₀ t := mul_pos hr (Real.exp_pos _)

theorem reference_fourth {r₀ t : ℝ} (hr : 0<r₀) (ht : 0≤t) :
    (referenceRadius r₀ t)^4 = r₀^4+2*t := by
  have arg : 0<1+(2/r₀^4)*t := by positivity
  have ee : (Real.exp (age r₀ t/2))^4 = 1+(2/r₀^4)*t := by
    rw [←Real.exp_nat_mul]
    push_cast
    rw [show (4:ℝ)*(age r₀ t/2)=Real.log (1+(2/r₀^4)*t) by unfold age;ring,Real.exp_log arg]
  rw [referenceRadius,mul_pow,ee]
  field_simp

theorem age_derivative {r₀ t : ℝ} (hr : 0<r₀) (ht : 0<t) :
    HasDerivAt (age r₀) (1/(referenceRadius r₀ t)^4) t := by
  have arg : 0<1+(2/r₀^4)*t := by positivity
  have d := ((((hasDerivAt_id t).const_mul (2/r₀^4)).const_add 1).log arg.ne').div_const 2
  apply d.congr_deriv
  rw [reference_fourth hr ht.le]
  dsimp
  field_simp [hr.ne',arg.ne',show r₀^4+2*t≠0 by positivity]

theorem reference_derivative {r₀ t : ℝ} (hr : 0<r₀) (ht : 0<t) :
    HasDerivAt (referenceRadius r₀) (1/(2*(referenceRadius r₀ t)^3)) t := by
  have d := (((age_derivative hr ht).div_const 2).exp).const_mul r₀
  apply d.congr_deriv
  have p := reference_pos hr t
  change r₀*(Real.exp (age r₀ t/2)*((1/(referenceRadius r₀ t)^4)/2))=_
  rw [←mul_assoc]
  change referenceRadius r₀ t*((1/(referenceRadius r₀ t)^4)/2)=_
  field_simp [p.ne']

theorem age_onto {r₀ : ℝ} (hr : 0<r₀) (s : ℝ) (hs : 0<s) :
    ∃ t,0<t ∧ age r₀ t=s := by
  let t:=r₀^4*(Real.exp (2*s)-1)/2
  have exp1 := Real.one_lt_exp_iff.mpr (show 0<2*s by linarith)
  have tp : 0<t := by dsimp [t];positivity
  refine ⟨t,tp,?_⟩
  unfold age
  rw [show 1+2/r₀^4*t=Real.exp (2*s) by dsimp [t];field_simp [hr.ne'];ring,Real.log_exp]
  ring

theorem age_atTop {r₀ : ℝ} (hr : 0<r₀) : Tendsto (age r₀) atTop atTop := by
  have linear : Tendsto (fun t:ℝ=>(2/r₀^4)*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  exact (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 linear)).atTop_div_const (by norm_num)

/-- The physical fourth-root coefficient follows with the canonical clock and
reference radius specified explicitly from the initial positive scale. -/
theorem canonical_geometric_length {m r₀ : ℝ} (hm : 0<m) (hr : 0<r₀) (h : ℝ → ℝ → ℝ)
    (sh : ContDiff ℝ ∞ (fun z:ℝ×ℝ=>h z.1 z.2)) (per : ∀s,Function.Periodic (h s) period)
    (pos : ∀s x,0<1+h s x) (initial : moment m 1 (complexify (h 0))<basinRadius)
    (motion : ∀t,0<t → ∀y,
      (conj (deriv (fun z=>evolvingPosition (referenceRadius r₀) (age r₀) (coveredRadius m h) z y) t)*
        normal (evolvingPosition (referenceRadius r₀) (age r₀) (coveredRadius m h) t) y).re =
        -force (evolvingPosition (referenceRadius r₀) (age r₀) (coveredRadius m h) t) y) :
    Tendsto (fun t=>materialLength (evolvingPosition (referenceRadius r₀) (age r₀)
      (coveredRadius m h) t) (period*m)^4/t) atTop (𝓝 (2*(period*m)^4)) :=
  geometric_radial_length hm h sh per pos initial _ _ (reference_pos hr)
    (fun _ ht=>reference_fourth hr ht.le) (age_atTop hr) (age_onto hr)
    (fun _ ht=>age_derivative hr ht) (fun _ ht=>reference_derivative hr ht) motion

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.canonical_geometric_length
