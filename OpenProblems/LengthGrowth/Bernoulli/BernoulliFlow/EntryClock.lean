import BernoulliFlow.EntryShift
import SolitonClassification.Minimum.Witness

/-! # Fixing the scale and phase on the true lemniscate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

open BernoulliGeometry

def rho := Physical.scale Minimum.lemniscate
def K := Physical.k Minimum.lemniscate
def D := Physical.v Minimum.lemniscate

theorem rho_pos : 0 < rho := Physical.positive _
theorem rho_eq : rho*tau=arc (2*π) := Physical.period _

theorem root_ge (x : ℝ) : 1 ≤ root x := by
  nlinarith only [sq_nonneg (cos x),root_pos x,root_sq x]

theorem rho_le : rho ≤ 1 := by
  apply le_of_mul_le_mul_right _ tp
  rw [rho_eq,one_mul]
  have h := intervalIntegral.integral_mono_on (μ:=volume) (f:=BernoulliGeometry.speed) tp.le
    (speed_continuous.intervalIntegrable ..)
    (continuous_const (y:=(1:ℝ)) |>.intervalIntegrable ..)
    (fun t _ => inv_le_one_of_one_le₀ (root_ge t))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at h
  exact h

theorem clock_pi (u : ℝ) : arc (u+π)=arc u+arc π := by
  have h : Function.Periodic BernoulliGeometry.speed π := by
    intro x;simp only [BernoulliGeometry.speed,root,cos_add_pi,neg_sq]
  have c := speed_continuous
  unfold arc
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 u) (c.intervalIntegrable u (u+π)),
    h.intervalIntegral_add_eq u 0,zero_add]

theorem rho_pi : rho*π=arc π := by
  have a := rho_eq
  rw [tau,show 2*π=π+π by ring,clock_pi] at a
  linarith only [a]

theorem angle_plus (s : ℝ) : angle (s+rho*π)=angle s+π := by
  apply arc_strictMono.injective
  rw [arc_angle,clock_pi,arc_angle,rho_pi]

theorem angle_minus (s : ℝ) : angle (-s)= -angle s := by
  have m (u : ℝ) : arc (-u)= -arc u := by
    have e := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=u) BernoulliGeometry.speed
    have b : (fun x => BernoulliGeometry.speed (-x))=BernoulliGeometry.speed := by funext x; simp only [BernoulliGeometry.speed,root,cos_neg]
    rw [b,neg_zero,intervalIntegral.integral_symm (a:=0) (b:=-u)] at e
    exact (neg_eq_iff_eq_neg.mp e.symm)
  apply arc_strictMono.injective;rw [arc_angle,m,arc_angle]

theorem K_eq (t : ℝ) : K t=rho*(3*(sin (angle (rho*t))/root (angle (rho*t)))) := rfl
theorem K_p : Function.Periodic K tau := (Physical.normalized Minimum.lemniscate).pk
theorem K_d (t : ℝ) : HasDerivAt K (D t) t := (Physical.normalized Minimum.lemniscate).dk t

theorem D_d (t : ℝ) : HasDerivAt D (-2/9*K t^3) t := by
  apply ((Physical.normalized Minimum.lemniscate).dv t).congr_deriv
  change rho^3*(-2/9*curvature (angle (rho*t))^3)= -2/9*(rho*curvature (angle (rho*t)))^3
  ring

@[fun_prop] theorem K_c : Continuous K := cont K_d
@[fun_prop] theorem D_c : Continuous D := cont D_d

theorem K_anti (t : ℝ) : K (t+π)= -K t := by
  rw [K_eq,K_eq,mul_add,angle_plus,sin_add_pi,root,root,cos_add_pi,neg_sq]
  ring

theorem K_odd (t : ℝ) : K (-t)= -K t := by
  rw [K_eq,K_eq,mul_neg,angle_minus,sin_neg,root,root,cos_neg]
  ring

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.rho_le
#print axioms BernoulliFlow.Entry.K_anti
#print axioms BernoulliFlow.Entry.K_odd
#print axioms BernoulliFlow.Entry.D_d
