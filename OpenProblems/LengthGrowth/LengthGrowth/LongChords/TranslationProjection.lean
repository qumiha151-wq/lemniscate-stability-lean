import LengthGrowth.LongChords.EvenApproximation

/-! # Polynomial angular correctors for the two translation components -/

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

namespace Moments
variable {n : ℕ} {f g W : ℝ → ℝ} {i j : ℝ}

abbrev Pair := ℝ × ℝ
def Rotates (γ : ℝ → Pair) (a t : ℝ) :=
  HasDerivAt (fun s => (γ s).1) (a*(γ t).2) t ∧
  HasDerivAt (fun s => (γ s).2) (-a*(γ t).1) t

structure Jet where
  h : Pair → ℝ
  d : Pair → ℝ
  dd : Pair → ℝ
  ch : Continuous h
  cd : Continuous d
  cdd : Continuous dd
  first : ∀ {γ : ℝ → Pair} {a t},Rotates γ a t →
    HasDerivAt (fun s => h (γ s)) (a*d (γ t)) t
  second : ∀ {γ : ℝ → Pair} {a t},Rotates γ a t →
    HasDerivAt (fun s => d (γ s)) (a*dd (γ t)) t

namespace Jet

def one : Jet where
  h := fun _ => 1
  d := fun _ => 0
  dd := fun _ => 0
  ch := continuous_const
  cd := continuous_const
  cdd := continuous_const
  first := by intro _ _ t _;simpa only [mul_zero] using hasDerivAt_const t (1:ℝ)
  second := by intro _ _ t _;simpa only [mul_zero] using hasDerivAt_const t (0:ℝ)

def cosJet : Jet where
  h := Prod.fst
  d := Prod.snd
  dd := fun z => -z.1
  ch := continuous_fst
  cd := continuous_snd
  cdd := continuous_fst.neg
  first := fun h => h.1
  second := by intro _ _ _ h;rw [mul_neg,←neg_mul];exact h.2

def sinJet : Jet where
  h := Prod.snd
  d := fun z => -z.1
  dd := fun z => -z.2
  ch := continuous_snd
  cd := continuous_fst.neg
  cdd := continuous_snd.neg
  first := by intro _ _ _ h;rw [mul_neg,←neg_mul];exact h.2
  second := by intro _ _ _ h;rw [mul_neg];exact h.1.neg

def prod (v u : Jet) : Jet where
  h := fun z => v.h z*u.h z
  d := fun z => v.d z*u.h z+v.h z*u.d z
  dd := fun z => v.dd z*u.h z+2*v.d z*u.d z+v.h z*u.dd z
  ch := v.ch.mul u.ch
  cd := (v.cd.mul u.ch).add (v.ch.mul u.cd)
  cdd := ((v.cdd.mul u.ch).add ((continuous_const.mul v.cd).mul u.cd)).add (v.ch.mul u.cdd)
  first := by
    intro _ _ _ h
    apply ((v.first h).mul (u.first h)).congr_deriv
    ring
  second := by
    intro _ _ _ h
    apply (((v.second h).mul (u.first h)).add ((v.first h).mul (u.second h))).congr_deriv
    ring

def mono : ℕ → Jet
  | 0 => one
  | n+1 => (mono n).prod cosJet

def coeff (h : Jet) (x w : ℝ) (z : Pair) :=
  (5*x^2-3)*h.h z-12*x*w*h.d z-4*x^2*h.dd z

end Jet

end Moments
end Rotor
end Oscillation
end Recovery

end

/-! ## Monomial identities without division by the angle coordinate -/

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

namespace Moments
variable {n : ℕ} {f g W : ℝ → ℝ} {i j : ℝ}

namespace Jet
theorem monomial (n : ℕ) (x w : ℝ) :
    (mono n).h (x,w)=x^n ∧ x*(mono n).d (x,w)=n*w*x^n ∧
    x^2*(mono n).dd (x,w)=n*((n-1:ℝ)*w^2-x^2)*x^n := by
  induction n with
  | zero => simp [mono,one]
  | succ n v =>
    obtain ⟨a,b,c⟩ := v
    simp only [mono,prod,cosJet,Nat.cast_succ,pow_succ x n,a]
    refine ⟨trivial,?_,?_⟩
    · linear_combination x*b
    · linear_combination x*c+2*x*w*b

theorem first_coeff (n : ℕ) {x w : ℝ} (l : x^2+w^2=1) :
    (mono n).coeff x w (x,w)=
      (2*n+1)*((2*n+5)*x^(n+2)-(2*n+3)*x^n) := by
  obtain ⟨a,b,c⟩ := monomial n x w
  rw [coeff,a,pow_add]
  linear_combination -12*w*b-4*c-(4*(n:ℝ)^2+8*n)*x^n*l

theorem second_coeff (n : ℕ) {x w : ℝ} (l : x^2+w^2=1) :
    ((mono n).prod sinJet).coeff x w (x,w)=
      (2*n+3)*((2*n+7)*x^(n+2)-(2*n+1)*x^n)*w := by
  obtain ⟨a,b,c⟩ := monomial n x w
  simp only [coeff,prod,sinJet,a,pow_add]
  linear_combination (8*x^2-12*w^2)*b-4*w*c-(4*(n:ℝ)^2+8*n)*x^n*w*l

end Jet

end Moments
end Rotor
end Oscillation
end Recovery

end

/-! ## Closure under linear combinations of monomial tests -/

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

namespace Moments
variable {n : ℕ} {f g W : ℝ → ℝ} {i j : ℝ}

namespace Jet
def linear (a : ℝ) (v u : Jet) : Jet where
  h := fun z => a*v.h z+u.h z
  d := fun z => a*v.d z+u.d z
  dd := fun z => a*v.dd z+u.dd z
  ch := (continuous_const.mul v.ch).add u.ch
  cd := (continuous_const.mul v.cd).add u.cd
  cdd := (continuous_const.mul v.cdd).add u.cdd
  first := by
    intro _ _ _ h
    apply (((v.first h).const_mul a).add (u.first h)).congr_deriv
    ring
  second := by
    intro _ _ _ h
    apply (((v.second h).const_mul a).add (u.second h)).congr_deriv
    ring

def zero := linear (-1) one one
def mul (a : ℝ) (v : Jet) := linear a v zero

theorem lin (a : ℝ) (v u : Jet) (x w z) :
    (linear a v u).coeff x w z=a*v.coeff x w z+u.coeff x w z := by
  simp only [coeff,linear]
  ring

theorem zero_coeff (x w z) : zero.coeff x w z=0 := by rw [zero,lin];ring

theorem mul_coeff (a : ℝ) (v : Jet) (x w z) :
    (mul a v).coeff x w z=a*v.coeff x w z := by rw [mul,lin,zero_coeff,add_zero]

end Jet

def Realized (f : ℝ → ℝ) (q : ℝ → ℝ) :=
  ∃ h : Jet,∀ x w : ℝ,x^2+w^2=1 → h.coeff x w (x,w)=f x*q w

theorem Tests.realize (a : Tests i j f) (q : ℝ → ℝ)
    (b : ∀ n : ℕ,Realized (fun x => (2*n+j)*x^(n+2)-(2*n+i)*x^n) q) :
    Realized f q := by
  induction a with
  | zero => exact ⟨Jet.zero,fun x w _ => by rw [Jet.zero_coeff,zero_mul]⟩
  | basis n => exact b n
  | add _ _ h k =>
    obtain ⟨v,u⟩ := h
    obtain ⟨s,r⟩ := k
    exact ⟨Jet.linear 1 v s,fun x w l => by rw [Jet.lin,u x w l,r x w l,one_mul,add_mul]⟩
  | mul a _ h =>
    obtain ⟨v,u⟩ := h
    exact ⟨Jet.mul a v,fun x w l => by rw [Jet.mul_coeff,u x w l,mul_assoc]⟩

end Moments
end Rotor
end Oscillation
end Recovery

end

/-! ## The two translation modes in the uniform closure -/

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

namespace Moments
variable {n : ℕ} {f g W : ℝ → ℝ} {i j : ℝ}

theorem translation (l : 0<ε) : ∃ h k : Jet,∀ x w : ℝ,0≤x → x^2+w^2=1 →
    |(5*x*w-3*mean*w)-h.coeff x w (x,w)|≤ε ∧
    |(5*x^2-2-3*mean*x)-k.coeff x w (x,w)|≤ε := by
  obtain ⟨f,e,r⟩ := projection_odd ε l
  obtain ⟨g,d,s⟩ := projection_even ε l
  have b (n : ℕ) : Realized (fun x => (2*n+7)*x^(n+2)-(2*n+1)*x^n) id := by
    refine ⟨Jet.mul (2*n+3)⁻¹ ((Jet.mono n).prod Jet.sinJet),fun x w i => ?_⟩
    rw [Jet.mul_coeff,Jet.second_coeff n i,id_eq,←mul_assoc _ _ w,inv_mul_cancel_left₀ (by positivity)]
  have a (n : ℕ) : Realized (fun x => (2*n+5)*x^(n+2)-(2*n+3)*x^n) (fun _ => 1) := by
    refine ⟨Jet.mul (2*n+1)⁻¹ (Jet.mono n),fun x w i => ?_⟩
    rw [Jet.mul_coeff,Jet.first_coeff n i,inv_mul_cancel_left₀ (by positivity),mul_one]
  obtain ⟨h,u⟩ := e.realize id b
  obtain ⟨k,v⟩ := d.realize (fun _ => 1) a
  refine ⟨h,k,fun x w z i => ?_⟩
  have q : x∈Icc (0:ℝ) 1 := ⟨z,by nlinarith [sq_nonneg w]⟩
  have p : |w|≤1 := by nlinarith [sq_abs w,sq_nonneg x]
  rw [u x w i,v x w i,id_eq,mul_one,←sub_mul,←sub_mul,abs_mul]
  exact ⟨(mul_le_mul_of_nonneg_left p (abs_nonneg _)).trans (by rw [mul_one];exact r x q),s x q⟩

end Moments
end Rotor
end Oscillation
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.Jet.prod
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.Jet.first_coeff
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.Jet.second_coeff
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.Tests.realize
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.translation
