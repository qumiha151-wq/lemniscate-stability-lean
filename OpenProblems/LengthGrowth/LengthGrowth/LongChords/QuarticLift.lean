import LengthGrowth.LongChords.QuarticClock

/-! # Lifting the perturbed quartic oscillator -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Rotor
open OscillatorMean
variable {r φ v₀ ν p : ℝ → ℝ}

def horiz (x : ℝ) := x/√2
def vert (x y : ℝ) := -√2*y/radicand x

theorem unit (h : (x^2/2)^2+y^2=1) : horiz x^2+vert x y^2=1 := by
  unfold horiz vert
  rw [div_pow,div_pow,mul_pow,neg_sq,rsq,Real.sq_sqrt (by norm_num)]
  field_simp
  linarith only [h]

theorem velocity (h : (x^2/2)^2+y^2=1) (t : ℝ) :
    ((-√2*(-x^3/2*t))*radicand x-(-√2*y)*(x/radicand x*(y*t)))/(radicand x)^2
    =radicand x/2*t*horiz x := by
  have p := rpos x
  have q : (0:ℝ)<√2 := by positivity
  unfold horiz
  field_simp
  have j : radicand x^4=(2+x^2)^2 := by rw [show 4=2*2 by rfl,pow_mul,rsq]
  ring_nf
  rw [Real.sq_sqrt (by norm_num),j,rsq]
  linear_combination 4*x*t*h

theorem horizontal (x y t : ℝ) :
    y*t/√2= -(radicand x/2*t)*vert x y := by
  have p := rpos x
  unfold vert
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]

end Rotor
end Oscillation
end Recovery

end

/-! ## Angular representation for the forced orbit -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Rotor
open OscillatorMean
variable {r φ v₀ ν p : ℝ → ℝ}

structure Normalized (u p ν : ℝ → ℝ) : Prop where
  freq : Continuous ν
  level : ∀ x,(u x^2/2)^2+p x^2=1
  first : ∀ x,HasDerivAt u (p x*ν x) x
  second : ∀ x,HasDerivAt p (-(u x)^3/2*ν x) x

namespace Normalized
variable (nrm : Normalized u p ν)
include nrm

theorem polar : ∃ θ : ℝ → ℝ,
    (∀ x,HasDerivAt θ (radicand (u x)/2*ν x) x) ∧
    (∀ x,u x=height (θ x)) ∧ (∀ x,vert (u x) (p x)=sin (θ x)) := by
  have c : Continuous u := continuous_iff_continuousAt.mpr fun x => (nrm.first x).continuousAt
  let k x := radicand (u x)/2*ν x
  have h : Continuous k := ((rcont.comp c).div_const _).mul nrm.freq
  have i (x) : HasDerivAt (fun x => horiz (u x)) (-(k x)*vert (u x) (p x)) x := by
    convert! (nrm.first x).div_const (√2) using 1
    exact (horizontal (u x) (p x) (ν x)).symm
  have j (x) : HasDerivAt (fun x => vert (u x) (p x)) (k x*horiz (u x)) x := by
    have y := ((nrm.second x).const_mul (-√2)).div
      ((dr (u x)).comp x (nrm.first x)) (rpos _).ne'
    convert! y using 1
    exact (velocity (nrm.level x) (ν x)).symm
  obtain ⟨θ,r,s,t⟩ := lift_rotating_pair h i j (unit (nrm.level 0))
  refine ⟨θ,r,fun x => ?_,t⟩
  have e := s x
  rw [height,←e]
  exact (mul_div_cancel₀ _ (show √(2:ℝ)≠0 by positivity)).symm

end Normalized

end Rotor
end Oscillation
end Recovery

end

/-! ## Phase and integer winding of a closed normalized orbit -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Rotor
open OscillatorMean
variable {r φ v₀ ν p : ℝ → ℝ}

namespace Normalized
variable (nrm : Normalized u p ν)
include nrm

theorem phase (i : u T=u 0) (j : p T=p 0) :
    ∃ φ : ℝ → ℝ,(∀ x,HasDerivAt φ (ν x) x) ∧
      (∀ x,u x=orbit (φ x)) ∧ (∀ x,p x=momentum (φ x)) ∧
      ∃ n : ℤ,φ T=φ 0+n*period := by
  obtain ⟨θ,a,h,g⟩ := nrm.polar
  refine ⟨arc ∘ θ,?_,?_,?_,?_⟩
  · intro x
    convert! (darc (θ x)).comp x (a x) using 1
    rw [weight,←h x]
    have z := rpos (u x)
    field_simp
  · intro x
    rw [Function.comp_apply,orbit,left,h x]
  · intro x
    have z := rpos (u x)
    rw [Function.comp_apply,momentum,orbit,left,←h x,←g x,vert]
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
  · have s : sin (θ T)=sin (θ 0) := by rw [←g,←g,i,j]
    have e : cos (θ T)=cos (θ 0) := by
      apply mul_left_cancel₀ (show √(2:ℝ)≠0 by positivity)
      exact (h T).symm.trans (i.trans (h 0))
    have o : cos (θ T-θ 0)=1 := by
      rw [cos_sub,s,e]
      linarith only [Real.sin_sq_add_cos_sq (θ 0)]
    obtain ⟨n,f⟩ := (Real.cos_eq_one_iff _).mp o
    exact ⟨n,by simp only [Function.comp_apply,show θ T=θ 0+n*(2*π) by linarith only [f],shift]⟩

theorem turns (i : u T=u 0) (j : p T=p 0) :
    ∃ n : ℤ,(∫ x in 0..T,ν x)=n*period := by
  obtain ⟨φ,a,_,_,n,l⟩ := nrm.phase i j
  refine ⟨n,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => a x)
    (nrm.freq.intervalIntegrable _ _),l]
  ring

end Normalized
end Rotor
end Oscillation
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.unit
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.velocity
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Normalized.polar
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Normalized.phase
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Normalized.turns
