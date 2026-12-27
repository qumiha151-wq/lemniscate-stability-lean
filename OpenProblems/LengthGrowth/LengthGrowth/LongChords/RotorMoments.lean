import LengthGrowth.LongChords.ActivePhase

/-! # The two angular moment recurrences -/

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

def abscissa (t) := orbit t^2/2
def power (n : ℕ) (t : ℝ) := abscissa t^n
def moment (n) := ∫ t in 0..period,power n t
def tail (n) := moment n-moment (n+2)

theorem nonneg (t) : 0≤abscissa t := by unfold abscissa;positivity
theorem unit (t) : abscissa t^2+momentum t^2=1 := level t
theorem within (t) : abscissa t∈Icc (0:ℝ) 1 :=
  ⟨nonneg t,by nlinarith only [unit t,sq_nonneg (abscissa t-1),sq_nonneg (momentum t)]⟩
theorem cx : Continuous abscissa := (cont.pow 2).div_const _
theorem cpow (n) : Continuous (power n) := cx.pow n

theorem dX (t) : HasDerivAt abscissa (orbit t*momentum t) t := by
  apply (((deriv_orbit t).pow 2).div_const 2).congr_deriv
  norm_num
  ring

theorem generator (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => orbit s*momentum s*power n s)
      ((2*n+1)*power n t-(2*n+3)*power (n+2) t) t := by
  have i : orbit t^2=2*abscissa t := by unfold abscissa;ring
  have r : momentum t^2=1-abscissa t^2 := by linarith only [unit t]
  have j : orbit t^4=4*abscissa t^2 := by rw [show orbit t^4=(orbit t^2)^2 by ring,i];ring
  have d : HasDerivAt (fun s => orbit s*momentum s) (1-3*abscissa t^2) t := by
    apply ((deriv_orbit t).mul (deriv_momentum t)).congr_deriv
    linarith only [r,j]
  apply (d.mul ((dX t).pow n)).congr_deriv
  simp only [power,Pi.pow_apply,pow_add]
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    linear_combination (n+1:ℝ)*abscissa t^n*momentum t^2*i + (n+1:ℝ)*abscissa t^n*2*abscissa t*r

end Moments
end Rotor
end Oscillation
end Recovery

end

/-! ## Two parity recurrences -/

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

theorem recurrence (n : ℕ) :
    (2*n+1)*moment n=(2*n+3)*moment (n+2) := by
  have a : Continuous (fun t => (2*n+1)*power n t) := continuous_const.mul (cpow n)
  have b : Continuous (fun t => (2*n+3)*power (n+2) t) := continuous_const.mul (cpow _)
  have s := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=period)
    (fun t _ => generator n t) ((a.sub b).intervalIntegrable _ _)
  have h : momentum period=0 := by simpa only [zero_add,m0] using vel_periodic 0
  rw [intervalIntegral.integral_sub (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,h,m0] at s
  simpa only [moment,mul_zero,zero_mul,sub_zero,sub_eq_zero] using s

theorem odd_step (n : ℕ) :
    (2*n+3)*moment (n+1)=(2*n+5)*moment (n+2+1) := by
  have v := recurrence (n+1)
  rw [show n+1+2=n+2+1 by omega,Nat.cast_add,Nat.cast_one] at v
  linarith only [v]

theorem tail_step (n : ℕ) :
    (2*n+1)*tail n=(2*n+7)*tail (n+2) := by
  have v := recurrence (n+2)
  rw [Nat.cast_add,Nat.cast_ofNat] at v
  unfold tail
  linarith only [recurrence n,v]

theorem start : moment 0=period ∧ moment 1=period*mean ∧
    moment 2=period/3 ∧ moment 3=3*period*mean/5 := by
  have a : moment 0=period := by simp [moment,power]
  have b : moment 1=period*mean := by
    simp only [moment,power,pow_one,abscissa,mean]
    rw [mul_div_cancel₀ _ length.ne']
  have c := recurrence 0
  have d := recurrence 1
  norm_num at c d
  exact ⟨a,b,by linarith only [a,c],by linarith only [b,d]⟩

end Moments
end Rotor
end Oscillation
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.generator
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.recurrence
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.odd_step
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.tail_step
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.start
