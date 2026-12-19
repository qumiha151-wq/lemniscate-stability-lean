import BernoulliFlow.EntryResidual

/-! # The exact energy pins down the first harmonic -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

theorem tail_product {f : ℝ → ℝ} (cf : Continuous f) :
    |av (fun t => f t*barK t)-2.39122*fund f| ≤ 0.077*rms f := by
  have i := (r_cs cf tail_c).trans (mul_le_mul_of_nonneg_left tail_small (rn _))
  unfold tail at i
  simp only [mul_sub] at i
  rw [av_sub (by fun_prop) (by fun_prop),av_right,mul_comm (rms f)] at i
  exact i

def delta (t : ℝ) := K t-barK t
def velocity (t : ℝ) := D t-barD t

@[fun_prop] theorem delta_c : Continuous delta := by unfold delta;fun_prop
@[fun_prop] theorem velocity_c : Continuous velocity := by unfold velocity;fun_prop

theorem delta_p : Function.Periodic delta tau := K_p.sub barK_p

theorem delta_d (t : ℝ) : HasDerivAt delta (velocity t) t := (K_d t).sub (barK_d t)

theorem size : rms delta ≤ 0.84 := by
  have a : rms K ≤ 1.7 := (le_abs_self _).trans
    (abs_le_of_sq_le_sq (by linarith only [K_budget.2]) (by norm_num))
  have i := (abs_le.mp (tail_product K_c)).1
  apply (sq_le_sq₀ (rn _) (by norm_num)).mp
  unfold delta
  rw [r_sub K_c barK_c]
  linarith only [a,i,K_lower,K_budget.2,bar_energy]

theorem scale_fix :
    2*(av (fun t => delta t*barK t))=rms K^2-rms barK^2-rms delta^2 := by
  unfold delta
  simp only [sub_mul]
  rw [av_sub (by fun_prop) (by fun_prop),r_sub K_c barK_c,
    show av (fun t => barK t*barK t)=rms barK^2 by rw [rsq];simp only [sq]]
  ring

theorem first_loss (h : 0.00025 ≤ rms delta) : |fund delta| ≤ 0.22*rms delta := by
  have i := abs_le.mp (tail_product delta_c)
  have t := mul_le_mul_of_nonneg_right size (rn delta)
  rw [abs_le]
  constructor <;> linarith only [K_budget.1,K_budget.2,bar_energy,i.1,i.2,
    scale_fix,h,t,sq_nonneg (rms delta)]

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.tail_product
#print axioms BernoulliFlow.Entry.size
#print axioms BernoulliFlow.Entry.scale_fix
#print axioms BernoulliFlow.Entry.first_loss
