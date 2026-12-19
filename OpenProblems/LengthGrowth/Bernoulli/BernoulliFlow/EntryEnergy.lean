import BernoulliFlow.EntryClock

/-! # Exact bending and the sign of the principal sine -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

open BernoulliGeometry

theorem K_bound (t : ℝ) : |K t| ≤ 3 := by
  rw [K_eq,abs_mul,abs_of_pos rho_pos,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_div,
    abs_of_pos (root_pos _)]
  have h : |sin (angle (rho*t))|/root (angle (rho*t)) ≤ 1 :=
    (div_le_one (root_pos _)).mpr ((abs_sin_le_one _).trans (root_ge _))
  linarith only [mul_le_mul_of_nonneg_left h rho_pos.le,rho_le]

theorem K_energy : rms K^2 = 9/π := by
  have a := Minimum.lemniscate_product
  have h := Physical.energy Minimum.lemniscate
  rw [rsq,av,K,h,Physical.scale,tau]
  field_simp [pi_pos.ne']
  linarith only [a]

theorem K_budget : 2.864788 ≤ rms K^2 ∧ rms K^2 ≤ 2.864790 := by
  rw [K_energy,le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

theorem usable {E : ℝ} (h : tau^2*E ≤ 4*π^2+74) : E ≤ 2.87445 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos tp)
  unfold tau at *
  linarith only [h,pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2]

theorem K_nonneg {s : ℝ} (l : 0≤s) (u : s≤π) : 0≤K s := by
  have i : 0≤angle (rho*s) := by
    apply arc_strictMono.le_iff_le.mp
    rw [arc_zero,arc_angle]
    exact mul_nonneg rho_pos.le l
  have j : angle (rho*s) ≤ π := by
    apply arc_strictMono.le_iff_le.mp
    rw [arc_angle,←rho_pi]
    exact mul_le_mul_of_nonneg_left u rho_pos.le
  rw [K_eq]
  exact mul_nonneg rho_pos.le (mul_nonneg (by norm_num)
    (div_nonneg (sin_nonneg_of_nonneg_of_le_pi i j) (root_pos _).le))

theorem K_principal : 0 ≤ av (fun t => K t*si 1 t) := by
  rw [av]
  apply div_nonneg _ tp.le
  apply intervalIntegral.integral_nonneg tp.le
  intro t ht
  rw [si_one]
  by_cases l : t≤π
  · exact mul_nonneg (K_nonneg ht.1 l) (sin_nonneg_of_nonneg_of_le_pi ht.1 l)
  · have a : 0≤t-π := by linarith
    have b : t-π ≤ π := by linarith only [show t ≤ 2*π from ht.2]
    rw [show t=t-π+π by ring,K_anti,sin_add_pi,neg_mul_neg]
    exact mul_nonneg (K_nonneg a b) (sin_nonneg_of_nonneg_of_le_pi a b)

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.K_bound
#print axioms BernoulliFlow.Entry.K_energy
#print axioms BernoulliFlow.Entry.K_budget
#print axioms BernoulliFlow.Entry.usable
#print axioms BernoulliFlow.Entry.K_principal
