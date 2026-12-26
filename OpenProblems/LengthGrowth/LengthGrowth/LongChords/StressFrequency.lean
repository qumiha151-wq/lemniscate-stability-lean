import LengthGrowth.LongChords.QuarticLift

/-! # The forced phase equation and integral error -/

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

structure State (T ε : ℝ) where
  u : ℝ → ℝ
  p : ℝ → ℝ
  force : ℝ → ℝ
  len : 0<T
  scale : 0<ε
  pos : ∀ x,0<(u x^2/2)^2+p x^2
  loopU : u T=u 0
  loopP : p T=p 0
  du : ∀ x,HasDerivAt u (p x/ε) x
  dp : ∀ x,HasDerivAt p (force x-u x^3/(2*ε)) x
  cont : Continuous force
namespace State
variable (z₁ : State T ε)

def sqNorm (x : ℝ) := (z₁.u x^2/2)^2+z₁.p x^2
def root (x : ℝ) := √(√(z₁.sqNorm x))
def mark (x : ℝ) := z₁.u x/z₁.root x
def rate (x : ℝ) := z₁.p x/z₁.root x^2
def frequency (x : ℝ) := z₁.root x/ε-z₁.mark x*z₁.force x/(2*z₁.root x^2)
theorem positive (x) : 0<z₁.root x := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (z₁.pos x))
theorem square (x) : z₁.root x^2=√(z₁.sqNorm x) := Real.sq_sqrt (Real.sqrt_nonneg _)
theorem fourth (x) : z₁.root x^4=(z₁.u x^2/2)^2+z₁.p x^2 := by
  rw [show 4=2*2 by rfl,pow_mul,z₁.square,Real.sq_sqrt (show 0≤z₁.sqNorm x from (z₁.pos x).le)]
  rfl
theorem ends : z₁.root T=z₁.root 0 := by simp only [root,sqNorm,z₁.loopU,z₁.loopP]
theorem energy_deriv (x) : HasDerivAt z₁.sqNorm (2*z₁.p x*z₁.force x) x := by
  convert! ((((z₁.du x).pow 2).div_const 2).pow 2).add ((z₁.dp x).pow 2) using 1
  norm_num
  ring
theorem radial (x) : HasDerivAt z₁.root (z₁.rate x*z₁.force x/(2*z₁.root x)) x := by
  have l : 0<z₁.sqNorm x := z₁.pos x
  have k := ((z₁.energy_deriv x).sqrt l.ne').sqrt (Real.sqrt_pos.mpr l).ne'
  convert! k using 1
  rw [rate,z₁.square]
  unfold root
  ring
end State

end Rotor
end Oscillation
end Recovery

end

/-! ## The phase velocity from the perturbed oscillator -/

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

theorem mark_deriv (x) : HasDerivAt z₁.mark (z₁.rate x*z₁.frequency x) x := by
  have i := z₁.positive x
  have j := z₁.scale
  convert! (z₁.du x).div (z₁.radial x) i.ne' using 1
  unfold frequency mark rate
  field_simp

theorem rate_deriv (x) :
    HasDerivAt z₁.rate (-(z₁.mark x)^3/2*z₁.frequency x) x := by
  have i := z₁.positive x
  have j := z₁.scale
  convert! (z₁.dp x).div ((z₁.radial x).pow 2) (pow_ne_zero 2 i.ne') using 1
  unfold frequency mark rate
  norm_num
  field_simp
  linear_combination -4*ε*z₁.force x*(z₁.fourth x)

theorem cr : Continuous z₁.root := continuous_iff_continuousAt.mpr fun x => (z₁.radial x).continuousAt
theorem cm : Continuous z₁.mark := continuous_iff_continuousAt.mpr fun x => (z₁.mark_deriv x).continuousAt
theorem cv : Continuous z₁.rate := continuous_iff_continuousAt.mpr fun x => (z₁.rate_deriv x).continuousAt
theorem cf : Continuous z₁.frequency :=
  (z₁.cr.div_const ε).sub ((z₁.cm.mul z₁.cont).div
    (continuous_const.mul (z₁.cr.pow 2)) (fun x => (mul_pos (by norm_num : (0:ℝ)<2)
      (sq_pos_of_pos (z₁.positive x))).ne'))

theorem normalized : Normalized z₁.mark z₁.rate z₁.frequency := by
  refine ⟨z₁.cf,?_,z₁.mark_deriv,z₁.rate_deriv⟩
  intro x
  have z := z₁.positive x
  unfold mark rate
  field_simp
  linarith only [z₁.fourth x]

theorem phase :
    ∃ φ : ℝ → ℝ,(∀ x,HasDerivAt φ (z₁.frequency x) x) ∧
      (∀ x,z₁.mark x=orbit (φ x)) ∧ (∀ x,z₁.rate x=momentum (φ x)) ∧
      ∃ n : ℤ,φ T=φ 0+n*period :=
  z₁.normalized.phase (by rw [mark,mark,z₁.ends,z₁.loopU]) (by rw [rate,rate,z₁.ends,z₁.loopP])

end State
end Rotor
end Oscillation
end Recovery

end

/-! ## Eliminating phase and winding assumptions in the length estimate -/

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

def loss := ∫ x in 0..T,z₁.force x^2

theorem ratio (x) : z₁.root x^2*(z₁.mark x^2/2)=z₁.u x^2/2 := by
  have i := z₁.positive x
  unfold mark
  field_simp

theorem wave (o : Bounds C) (k : T≤C) (l : ∀ x,1/z₁.root x≤C)
    {y₁ : ℝ → ℝ} (pm : 0<m) (sh : y₁ T=y₁ 0+1)
    (d : ∀ x,HasDerivAt y₁ ((z₁.u x^2/2+ε^2)/m) x)
    (i : Continuous f) (j : Continuous g) (pf : Periodic f) (pg : Periodic g)
    (e : ∀ x,Phase.Time.radius (f (y₁ x)) (g (y₁ x))=m/z₁.root x^2) :
    ∃ z : Wave T ε C mean f g,(∫ x in 0..T,z.F x^2)=z₁.loss := by
  obtain ⟨φ,a,b,c,v⟩ := z₁.phase
  refine ⟨⟨period,orbit,cycle,z₁.len,k,z₁.scale,o.basic,z₁.root,φ,z₁.rate,z₁.force,
    y₁,m,pm,i,j,pf,pg,z₁.cv,z₁.cont,z₁.positive,l,fun x => o.height _,
    fun x => (c x).symm ▸ o.speed _,fun x => o.avg _,fun x => o.primitive _,
    z₁.ends,v,sh,e,?_,z₁.radial,?_⟩,rfl⟩
  · intro x
    rw [←b x]
    exact a x
  · intro x
    rw [←b x,z₁.ratio x]
    exact d x

def advance := ∫ x in 0..T,z₁.frequency x
theorem winding : ∃ n : ℤ,z₁.advance=n*period :=
  z₁.normalized.turns (by rw [mark,mark,z₁.ends,z₁.loopU]) (by rw [rate,rate,z₁.ends,z₁.loopP])

theorem bound (o : Bounds C) (x : ℝ) : |z₁.mark x|≤C := by
  obtain ⟨φ,_,l,_,_⟩ := z₁.phase
  rw [l x]
  exact o.height _

end State
end Rotor
end Oscillation
end Recovery

end

/-! ## Error between the stress phase integral and the winding -/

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

theorem pointwise (o : Bounds C) (k : ∀ x,1/z₁.root x≤C) (x : ℝ) :
    |z₁.root x-ε*z₁.frequency x|≤ε*C^3* |z₁.force x| := by
  have e := z₁.scale
  have r := z₁.positive x
  have j := zero_le_one.trans o.basic
  rw [show z₁.root x-ε*z₁.frequency x=
    (ε/2)*(z₁.mark x*(1/z₁.root x)^2)*z₁.force x by unfold frequency;field_simp;ring]
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (half_pos e),abs_of_nonneg (sq_nonneg ((1:ℝ)/z₁.root x))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [show C^3=C*C^2 by ring]
  exact mul_le_mul (half_le_self e.le)
    (mul_le_mul (z₁.bound o x) (pow_le_pow_left₀ (by positivity) (k x) 2) (by positivity) j)
    (by positivity) e.le

theorem integral (o : Bounds C) (l : T≤C) (k : ∀ x,1/z₁.root x≤C) :
    |(∫ x in 0..T,z₁.root x)-ε*z₁.advance|≤ε*C^3*√(C*z₁.loss) := by
  have e := z₁.len
  have i := z₁.scale
  have j := zero_le_one.trans o.basic
  have r := avg_square e zero_lt_one z₁.cont.abs (continuous_const (y:=1))
    (show Continuous (fun x => z₁.force x^2) from z₁.cont.pow 2)
    (fun _ => zero_le_one) (fun _ => sq_nonneg _) (fun _ => by simp) (avg_const e 1 0).le
  simp only [avg,zero_add,one_mul] at r
  field_simp at r
  have q : 0≤z₁.loss := intervalIntegral.integral_nonneg e.le (fun _ _ => sq_nonneg _)
  have v : (∫ x in 0..T,|z₁.force x|)≤√(C*z₁.loss) :=
    Real.le_sqrt_of_sq_le (r.trans (mul_le_mul_of_nonneg_right l q))
  have f : Continuous (fun x => ε*z₁.frequency x) := continuous_const.mul z₁.cf
  unfold advance
  rw [←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (z₁.cr.intervalIntegrable _ _)
      (f.intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs e.le).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (show 0≤ε*C^3 by positivity))
  rw [←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on e.le
    ((z₁.cr.sub f).abs.intervalIntegrable _ _)
    ((continuous_const.mul z₁.cont.abs).intervalIntegrable _ _) (fun x _ => z₁.pointwise o k x)

end State
end Rotor
end Oscillation
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.radial
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.fourth
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.phase
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.wave
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.winding
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.State.integral
