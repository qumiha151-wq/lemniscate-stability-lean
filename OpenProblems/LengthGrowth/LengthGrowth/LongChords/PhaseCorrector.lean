import LengthGrowth.LongChords.WeightedStress

/-! # The centred oscillator and the geometric phase integral -/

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

namespace State
variable (z₁ : State T ε)

def deviation (x) := z₁.mark x^2/2-mean
def integrand (x) := (z₁.u x^2/2+ε^2)/z₁.root x
def correction (x) := ε*z₁.frequency x*z₁.deviation x
def remainder (x) := (z₁.root x-ε*z₁.frequency x)*z₁.deviation x+ε^2/z₁.root x

theorem deviation_ct : Continuous z₁.deviation :=
  ((z₁.cm.pow 2).div_const _).sub continuous_const

theorem remainder_ct : Continuous z₁.remainder :=
  ((z₁.cr.sub (continuous_const.mul z₁.cf)).mul z₁.deviation_ct).add
    (continuous_const.div z₁.cr (fun x => (z₁.positive x).ne'))

theorem correction_ct : Continuous z₁.correction :=
  (continuous_const.mul z₁.cf).mul z₁.deviation_ct

theorem vanish : (∫ x in 0..T,z₁.correction x)=0 := by
  obtain ⟨φ,a,b,_,n,v⟩ := z₁.phase
  let f (x) := ε*prim (centred orbit mean) (φ x)
  have e (x) : HasDerivAt f (z₁.correction x) x := by
    have t := ((prime cycle.continuous (φ x)).comp x (a x)).const_mul ε
    unfold correction deviation
    rw [b x,show ε*z₁.frequency x*(orbit (φ x)^2/2-mean)=
      ε*(centred orbit mean (φ x)*z₁.frequency x) by unfold centred;ring]
    exact t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => e x)
    (z₁.correction_ct.intervalIntegrable _ _)]
  simp only [f,v,cycle.winding,sub_self]

theorem split_phase (x) :
    z₁.integrand x=mean*z₁.root x+z₁.correction x+z₁.remainder x := by
  have a := z₁.positive x
  unfold integrand correction remainder deviation
  rw [←z₁.ratio x]
  field_simp
  ring

end State
end Rotor
end Oscillation
end Recovery

end

/-! ## Estimating the difference between the local phase and the orbit average -/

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

namespace State
variable (z₁ : State T ε)

theorem correct (o : Bounds C) (l : ∀ x,1/z₁.root x≤C) (x : ℝ) :
    |z₁.remainder x|≤ε*C^4*|z₁.force x|+ε^2*C := by
  have u := z₁.positive x
  have e := z₁.scale
  have p := zero_lt_one.trans_le o.basic
  have r : |z₁.deviation x|≤C := by
    obtain ⟨φ,_,b,_⟩ := z₁.phase
    rw [deviation,b x]
    exact o.avg _
  have v := mul_le_mul (z₁.pointwise o l x) r (abs_nonneg _) (by positivity)
  unfold remainder
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (div_nonneg (sq_nonneg _) u.le)]
  apply add_le_add (v.trans_eq (by ring))
  exact (show ε^2/z₁.root x=ε^2*(1/z₁.root x) by ring).trans_le
    (mul_le_mul_of_nonneg_left (l x) (sq_nonneg _))

theorem f_bound (l : T≤C) : (∫ x in 0..T,|z₁.force x|)≤√(C*z₁.loss) := by
  have e := z₁.len
  have r := avg_square e zero_lt_one z₁.cont.abs (continuous_const (y:=1))
    (show Continuous (fun x => z₁.force x^2) from z₁.cont.pow 2)
    (fun _ => zero_le_one) (fun _ => sq_nonneg _) (fun _ => by simp) (avg_const e 1 0).le
  simp only [avg,zero_add,one_mul] at r
  field_simp at r
  have q : 0≤z₁.loss := intervalIntegral.integral_nonneg e.le (fun _ _ => sq_nonneg _)
  exact Real.le_sqrt_of_sq_le (r.trans (mul_le_mul_of_nonneg_right l q))

end State
end Rotor
end Oscillation
end Recovery

end

/-! ## The finite-frequency error of the geometric phase -/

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

namespace State
variable (z₁ : State T ε)

theorem phase_error (o : Bounds C) (l : T≤C) (k : ∀ x,1/z₁.root x≤C) :
    |mean*(∫ x in 0..T,z₁.root x)-(∫ x in 0..T,z₁.integrand x)|≤
      ε*C^4*√(C*z₁.loss)+ε^2*C^2 := by
  have p := z₁.len
  have e := z₁.scale
  have c := zero_lt_one.trans_le o.basic
  have i : Continuous (fun x => mean*z₁.root x) := continuous_const.mul z₁.cr
  have v : z₁.integrand=fun x => mean*z₁.root x+z₁.correction x+z₁.remainder x :=
    funext z₁.split_phase
  have j₁ : Continuous (fun x => mean*z₁.root x+z₁.correction x) := i.add z₁.correction_ct
  simp only [v]
  rw [intervalIntegral.integral_add (j₁.intervalIntegrable _ _)
    (z₁.remainder_ct.intervalIntegrable _ _),intervalIntegral.integral_add
    (i.intervalIntegrable _ _) (z₁.correction_ct.intervalIntegrable _ _),
    z₁.vanish,add_zero,intervalIntegral.integral_const_mul,←sub_sub,sub_self,zero_sub,abs_neg]
  have h : Continuous (fun s => ε*C^4*|z₁.force s|) := continuous_const.mul z₁.cont.abs
  have r : Continuous (fun s => ε*C^4*|z₁.force s|+ε^2*C) := h.add continuous_const
  have j := intervalIntegral.integral_mono_on p.le
    (z₁.remainder_ct.abs.intervalIntegrable 0 T (μ:=volume)) (r.intervalIntegrable _ _)
    (fun s _ => z₁.correct o k s)
  rw [intervalIntegral.integral_add (h.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at j
  apply (intervalIntegral.abs_integral_le_integral_abs p.le).trans
  apply j.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (z₁.f_bound l) (by positivity))
    ((mul_le_mul_of_nonneg_right l (by positivity)).trans_eq (by ring))

end State
end Rotor
end Oscillation
end Recovery

end

/-! ## Substitution for the phase functional in the bending coordinate -/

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

namespace State
variable (z₁ : State T ε)

theorem substitution {y₁ : ℝ → ℝ} (pm : 0<m) (sh : y₁ T=y₁ 0+1)
    (d : ∀ x,HasDerivAt y₁ ((z₁.u x^2/2+ε^2)/m) x)
    (i : Continuous f) (j : Continuous g) (pf : Periodic f) (pg : Periodic g)
    (e : ∀ x,Phase.Time.radius (f (y₁ x)) (g (y₁ x))=m/z₁.root x^2) :
    (∫ x in 0..T,z₁.integrand x)=total (fun s => √(m*rad f g s)) := by
  let h (s) := √(m*rad f g s)
  let a (x) := (z₁.u x^2/2+ε^2)/m
  have r : Continuous h := (continuous_const.mul (((i.pow 2).add (j.pow 2)).sqrt)).sqrt
  have u : Function.Periodic h 1 := by
    intro x
    simp only [h,rad,pf x,pg x]
  have l : Continuous z₁.u := continuous_iff_continuousAt.mpr fun x => (z₁.du x).continuousAt
  have k : Continuous a := (((l.pow 2).div_const _).add continuous_const).div_const _
  have b : z₁.integrand=fun x => (h ∘ y₁) x*a x := by
    funext x
    simp only [Function.comp_apply,h,rad,e x,a,integrand]
    have y := z₁.positive x
    rw [show m*(m/z₁.root x^2)=(m/z₁.root x)^2 by ring,Real.sqrt_sq (by positivity)]
    field_simp
  rw [b,intervalIntegral.integral_comp_mul_deriv (fun x _ => d x) k.continuousOn r,sh]
  exact (u.intervalIntegral_add_eq (y₁ 0) 0).trans (by rw [zero_add];rfl)

end State
end Rotor
end Oscillation
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.vanish
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.split_phase
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.correct
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.f_bound
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.phase_error
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.substitution
