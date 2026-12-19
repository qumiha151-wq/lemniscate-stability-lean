import OneTurnFlow.MaterialCenter

/-! # Second moment and the normal part of dilation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open OneTurnFlow

variable (p : ClosedFrenetCurve)

def P (s : ℝ) := inner ℝ (p.normal s) (centerVec p s)
def Q (s : ℝ) := inner ℝ (p.tangent s) (centerVec p s)
def r2 (s : ℝ) := ‖centerVec p s‖^2
def inertia := ∫ s in (0:ℝ)..p.period,r2 p s
def W (s : ℝ) := p.curvature s*r2 p s-2*P p s
def G (s : ℝ) := p.curvature s*r2 p s+3*P p s

@[fun_prop] theorem P_c : Continuous (P p) := (normal_c p).inner (center_c p)
@[fun_prop] theorem Q_c : Continuous (Q p) := p.tangent_continuous.inner (center_c p)
@[fun_prop] theorem r2_c : Continuous (r2 p) := (center_c p).norm.pow _
@[fun_prop] theorem W_c : Continuous (W p) :=
  (p.curvature_continuous.mul (r2_c p)).sub ((P_c p).const_mul _)
@[fun_prop] theorem G_c : Continuous (G p) :=
  (p.curvature_continuous.mul (r2_c p)).add ((P_c p).const_mul _)

theorem Z_p : Function.Periodic (centerVec p) p.period := by
  intro s;rw [centerVec,centerVec,p.curve_periodic]

theorem Q_p : Function.Periodic (Q p) p.period := by
  intro s;rw [Q,Q,p.tangent_periodic,Z_p]

theorem Q_d (s : ℝ) : HasDerivAt (Q p) (1+p.curvature s*P p s) s := by
  apply ((p.tangent_deriv s).inner ℝ (center_d p s)).congr_deriv
  rw [real_inner_self_eq_norm_sq,p.tangent_unit,one_pow,←Complex.real_smul,real_inner_smul_left]
  rfl

theorem r2_d (s : ℝ) : HasDerivAt (r2 p) (2*Q p s) s := by
  apply (center_d p s).norm_sq.congr_deriv
  rw [real_inner_comm,Q]

theorem split (s : ℝ) : P p s^2+Q p s^2=r2 p s := by
  let z := centerVec p s*conj (p.tangent s)
  have n : P p s=z.im := by
    rw [P,Complex.inner,ClosedFrenetCurve.normal,map_mul,←mul_assoc]
    simp [z,Complex.mul_re,Complex.mul_im]
  have t : Q p s=z.re := Complex.inner _ _
  have a : ‖z‖=‖centerVec p s‖ := by
    unfold z
    rw [norm_mul,Complex.norm_conj,p.tangent_unit,mul_one]
  rw [n,t,add_comm,sq,sq,←Complex.normSq_apply,Complex.normSq_eq_norm_sq,a,r2]

theorem periodic_integral {f h : ℝ → ℝ}
    (pf : Function.Periodic f p.period) (d : ∀ s,HasDerivAt f (h s) s) (c : Continuous h) :
    (∫ s in (0:ℝ)..p.period,h s)=0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    (c.intervalIntegrable ..),show f p.period=f 0 by simpa using pf 0,sub_self]

theorem force_work : (∫ s in (0:ℝ)..p.period,p.force s*P p s)= -p.energy := by
  let f (s : ℝ) := inner ℝ (p.stress s) (centerVec p s)
  have pf : Function.Periodic f p.period := by intro s;unfold f;rw [p.stress_periodic,Z_p]
  have d (s : ℝ) : HasDerivAt f (p.curvature s^2/2+p.force s*P p s) s := by
    apply ((p.stress_deriv s).inner ℝ (center_d p s)).congr_deriv
    rw [←Complex.real_smul,real_inner_smul_left]
    have a : inner ℝ (p.stress s) (p.tangent s)=p.curvature s^2/2 := by
      rw [Complex.inner]
      have h := p.tangent_mul_star_stress s
      change p.tangent s*conj (p.stress s)=_ at h
      rw [h]
      simp [Complex.mul_re,←Complex.ofReal_pow]
    rw [a];rfl
  have k := p.curvature_continuous
  have b : Continuous (fun s => p.curvature s^2/2) := by fun_prop
  have c : Continuous (fun s => p.force s*P p s) := p.force_continuous.mul (P_c p)
  have a := periodic_integral p pf d (b.add c)
  rw [intervalIntegral.integral_add (b.intervalIntegrable ..) (c.intervalIntegrable ..),
    intervalIntegral.integral_div] at a
  unfold ClosedFrenetCurve.energy
  linarith only [a]

end BernoulliFlow

#print axioms BernoulliFlow.force_work
#print axioms BernoulliFlow.split
