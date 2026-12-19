import BernoulliFlow.AngleClosure

/-! # Removing the first sine without losing derivative control -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

def amp (e : ℝ → ℝ) := 2*fund e
def sh (e : ℝ → ℝ) (t : ℝ) := e t-amp e*si 1 t
def sv (e h : ℝ → ℝ) (t : ℝ) := h t-amp e*co 1 t

@[fun_prop] theorem sh_c {e : ℝ → ℝ} (c : Continuous e) : Continuous (sh e) := by
  unfold sh;fun_prop

namespace Deviation
variable {e h : ℝ → ℝ} (a : Deviation e h)
include a

theorem axial : Axial (sh e) (sv e h) := by
  have c := a.ec
  have k := a.hc
  refine ⟨fun t => ?_,fun t => ?_,by unfold sv;fun_prop,?_,?_⟩
  · unfold sh;rw [a.ep,si_p 1 t]
  · apply ((a.ed t).sub ((si_d 1 t).const_mul (amp e))).congr_deriv
    unfold sv;norm_num
  · unfold sh;rw [av_sub c (by fun_prop),a.em,av_sm,av_si];ring
  unfold sh amp fund
  simp only [sub_mul]
  rw [av_sub (by fun_prop) (by fun_prop),av_left,av_ss]
  norm_num;ring

theorem mass :
    4*rms e^2-1.5*(firstC (sh e)^2+amp e^2)+5*rms (high (sh e))^2 ≤ rms h^2 := by
  have c := a.ec
  have k := a.hc
  have p := a.axial.principal
  have i := av_parts a.ep (co_p 1) a.ed (co_d 1) k (by fun_prop)
  rw [av_right] at i
  norm_num at i
  have b : av (fun t => h t*co 1 t)=fund e := by unfold fund;linarith only [i]
  have j : rms (sh e)^2=rms e^2-2*fund e^2 := by
    unfold sh
    rw [r_sub c (by fun_prop),av_right,rsq (fun t => amp e*si 1 t)]
    simp only [sq]
    rw [av_left,av_right,av_ss]
    unfold amp fund;norm_num;ring
  have m : rms (sv e h)^2=rms h^2-2*fund e^2 := by
    unfold sv
    rw [r_sub k (by fun_prop),av_right,b,rsq (fun t => amp e*co 1 t)]
    simp only [sq]
    rw [av_left,av_right,av_cc]
    unfold amp;norm_num;ring
  unfold amp
  linarith only [p,j,m]

theorem projected :
    1.18487*|firstC (sh e)| ≤ 0.61*rms (high (sh e))+0.104*rms e+1.092*rms e^2 := by
  have c := a.ec
  have p := explicit_reference.project (sh_c c)
  have i : av (fun t => sh e t*Turning.slope t)=av (fun t => e t*Turning.slope t) := by
    unfold sh;simp only [sub_mul]
    rw [av_sub (by fun_prop) (by fun_prop),av_left]
    have z : av (fun t => si 1 t*Turning.slope t)=0 := by unfold Turning.slope;av_ring;norm_num
    rw [z,mul_zero,sub_zero]
  rw [i,abs_le] at p
  have b := abs_le.mp a.force
  rw [←abs_of_pos (by norm_num : (0:ℝ)<1.18487),←abs_mul,abs_le]
  constructor <;> linarith only [p.1,p.2,b.1,b.2]
end Deviation
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Deviation.mass
#print axioms BernoulliFlow.Contraction.Deviation.projected
