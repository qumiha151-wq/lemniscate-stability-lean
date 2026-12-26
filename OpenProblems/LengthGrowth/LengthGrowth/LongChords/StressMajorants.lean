import LengthGrowth.LongChords.FiniteFrenet

/-! # Spatial majorants for the finite-frequency Frenet variables -/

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
namespace Frenet
variable {K : ℝ}

def jBound (K : ℝ) := (K+K)*K
def dBound (K : ℝ) := (1+2*K*jBound K)*K
def motionBound (K : ℝ) := (3*K+1+2*K)*K
def deflection (K : ℝ) := K*K*((K+1)*K)
def gain (K : ℝ) := K*dBound K+jBound K+motionBound K+deflection K

lemma j0 (i : 0≤K) : 0≤jBound K := by unfold jBound;positivity
lemma d0 (i : 0≤K) : 0≤dBound K := by have := j0 i;unfold dBound;positivity
lemma motion0 (i : 0≤K) : 0≤motionBound K := by unfold motionBound;positivity
lemma defl0 (i : 0≤K) : 0≤deflection K := by unfold deflection;positivity

theorem gains (i : 0≤K) :
    K*dBound K≤gain K ∧ jBound K≤gain K ∧ motionBound K≤gain K ∧ deflection K≤gain K := by
  unfold gain
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [mul_nonneg i (d0 i),j0 i,motion0 i,defl0 i]

theorem j_bound (hi : 0≤K) (e : |x|≤K) (p : |y|≤K)
    (l : |s|≤1) (r : |t|≤1) (z : 0<m) (k : 1/m≤K) : |(x*s+y*t)/m|≤jBound K := by
  rw [abs_div,abs_of_pos z,div_eq_mul_one_div]
  apply mul_le_mul _ k (by positivity) (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) l).trans e)
    ((mul_le_of_le_one_right (abs_nonneg _) r).trans p)

theorem d_bound (hi : 0≤K) (l : |s|≤1) (p : |y|≤K)
    (r : |t|≤jBound K) (z : 0<m) (k : 1/m≤K) :
    |(s-2*y*t)/m|≤dBound K := by
  rw [abs_div,abs_of_pos z,div_eq_mul_one_div]
  have := j0 hi
  apply mul_le_mul _ k (by positivity) (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  gcongr

end Frenet
end Recovery

end

/-! ## Uniform bounds for the two inverse components and their derivatives -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}
namespace Axis
variable (w : Axis c K ε m)

include w in
theorem nonneg : 0≤K := zero_le_one.trans w.large
theorem ebd (x) : |w.energy x|≤K := by
  rw [abs_of_nonneg (show 0≤w.energy x by unfold energy bend;positivity)]
  exact w.boundE x

theorem abd (x) : |w.inverse x|≤jBound K :=
  j_bound w.nonneg (w.ebd x) (w.boundP x) (w.boundT x) (w.boundN x) (w.ps x) (w.margin x)
theorem lbd (x) : |w.rotated x|≤jBound K := by
  unfold rotated
  rw [sub_eq_add_neg,←neg_mul]
  exact j_bound w.nonneg (w.ebd x) (by rw [abs_neg];exact w.boundP x)
    (w.boundN x) (w.boundT x) (w.ps x) (w.margin x)
theorem pbd (x) : |w.leftFactor x|≤dBound K :=
  d_bound w.nonneg (w.boundN x) (w.boundP x) (w.abd x) (w.ps x) (w.margin x)
theorem qbd (x) : |w.rightFactor x|≤dBound K :=
  d_bound w.nonneg (by rw [abs_neg];exact w.boundT x) (w.boundP x) (w.lbd x) (w.ps x) (w.margin x)

theorem zbd (x) : |w.tangent x|≤w.g x := by
  rw [tangent,abs_mul,abs_of_pos (w.pg' x)]
  exact mul_le_of_le_one_right (w.pg' x).le (w.boundT x)
theorem vbd (x) : |w.stress x|≤K*jBound K := by
  rw [stress,abs_mul,abs_of_pos w.mass]
  exact mul_le_mul w.upper (w.abd x) (abs_nonneg _) w.nonneg
theorem bbd (x) : |w.corrector x|≤K*jBound K := by
  rw [corrector,abs_mul,abs_neg]
  exact mul_le_mul (w.boundU x) (w.lbd x) (abs_nonneg _) w.nonneg

end Axis
end Frenet
end Recovery

end

/-! ## A common spatial majorant for the stress slope and remainder -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}
namespace Axis
variable (w : Axis c K ε m)

def charge (x : ℝ) := w.g x*(gain K*(|w.f x|+ε))
def weight (x : ℝ) := 2*(gain K)^2*(w.g x*(w.f x^2+ε^2))

include w in
theorem gain_pos : 0≤gain K := (j0 w.nonneg).trans (gains w.nonneg).2.1

theorem ch0 (x) : 0≤w.charge x := by
  have := w.pg' x
  have := w.gain_pos
  have := w.scale
  unfold charge
  positivity

theorem wt0 (x) : 0≤w.weight x := by
  have := w.pg' x
  unfold weight
  positivity

theorem prepay (x) : w.charge x^2≤w.g x*w.weight x := by
  have e : (|w.f x|+ε)^2≤2*(w.f x^2+ε^2) := by
    linarith only [sq_nonneg (|w.f x|-ε),sq_abs (w.f x)]
  unfold charge weight
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg (sq_nonneg (w.g x)) (sq_nonneg (gain K)))]

theorem single (x) (i : |y|≤gain K) :
    |w.g x*(y*w.f x)|≤w.charge x := by
  rw [abs_mul,abs_mul,abs_of_pos (w.pg' x)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul i (le_add_of_nonneg_right w.scale.le) (abs_nonneg _) w.gain_pos) (w.pg' x).le

theorem v_slope (x) : |deriv w.stress x|≤w.charge x := by
  rw [(w.dV x).deriv,mul_comm (w.g x) (w.f x),
    show m*(w.f x*w.g x*w.leftFactor x)=w.g x*(m*w.leftFactor x*w.f x) by ring]
  apply w.single
  rw [abs_mul,abs_of_pos w.mass]
  exact (mul_le_mul w.upper (w.pbd x) (abs_nonneg _) w.nonneg).trans (gains w.nonneg).1

theorem r_bound (x) : |w.residual x|≤ε*w.charge x := by
  rw [residual,abs_mul,abs_mul,abs_of_pos w.scale,abs_of_pos (w.pg' x),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ w.scale.le
  apply mul_le_mul_of_nonneg_left _ (w.pg' x).le
  apply (abs_sub _ _).trans
  rw [mul_add,abs_mul,abs_mul,abs_mul,abs_of_pos w.scale,
    mul_right_comm |w.u x|,mul_comm ε]
  exact add_le_add (mul_le_mul_of_nonneg_right ((mul_le_mul (w.boundU x) (w.qbd x)
    (abs_nonneg _) w.nonneg).trans (gains w.nonneg).1) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right ((w.abd x).trans (gains w.nonneg).2.1) w.scale.le)

end Axis
end Frenet
end Recovery

end

/-! ## Control of the two terms in the velocity -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}
namespace Axis
variable (w : Axis c K ε m)

theorem u0_bound (x) : |w.U₀ x|≤w.charge x := by
  let t := (3*w.energy x+ε^2)*w.N x+2*w.p x*w.T x
  have e : |t|≤3*K+1+2*K := by
    unfold t
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    apply add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (w.boundN x)).trans _)
      ((mul_le_of_le_one_right (by positivity) (w.boundT x)).trans _)
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos (show (0:ℝ)<3 by norm_num),abs_pow,abs_of_pos w.scale]
      exact add_le_add (mul_le_mul_of_nonneg_left (w.ebd x) (by norm_num))
        (pow_le_one₀ w.scale.le w.small)
    · exact mul_le_mul_of_nonneg_left (w.boundP x) (by norm_num)
  rw [show w.U₀ x=w.g x*((-t/m)*w.f x) by change -(w.g x*t*w.f x)/m=_; ring]
  apply w.single
  rw [abs_div,abs_neg,abs_of_pos w.mass,div_eq_mul_one_div]
  have := w.nonneg
  exact (mul_le_mul e w.lower (by have := w.mass;positivity) (by positivity)).trans
    (gains w.nonneg).2.2.1

theorem u1_bound (x) : |w.U₁ x|≤w.charge x := by
  let k := w.u x*w.T x/m*((w.energy x+ε^2)/m)
  have i := w.mass
  have j := w.nonneg
  have z : |k|≤deflection K := by
    unfold k deflection
    rw [abs_mul,abs_div,abs_div,abs_mul,abs_of_pos i,div_eq_mul_one_div,div_eq_mul_one_div |w.energy x+ε^2|]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (w.boundT x)).trans
        (w.boundU x)) w.lower (by positivity) j
    · apply mul_le_mul _ w.lower (by positivity) (by positivity)
      apply (abs_add_le _ _).trans
      rw [abs_pow,abs_of_pos w.scale]
      exact add_le_add (w.ebd x) (pow_le_one₀ w.scale.le w.small)
  rw [show w.U₁ x=w.g x*(k*w.f x) by
    unfold U₁ k energy
    field_simp
    linear_combination -(w.u x*w.T x*w.f x) * w.density x]
  exact w.single _ (z.trans (gains j).2.2.2)

end Axis
end Frenet
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frenet.gains
#print axioms LengthGrowth.LongChords.Recovery.Frenet.j_bound
#print axioms LengthGrowth.LongChords.Recovery.Frenet.d_bound
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.vbd
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.bbd
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.prepay
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.v_slope
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.r_bound
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.u0_bound
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.u1_bound
