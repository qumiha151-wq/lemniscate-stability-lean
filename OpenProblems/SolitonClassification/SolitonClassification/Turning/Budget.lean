import SolitonClassification.Turning.Circle

/-! # Quantitative estimates for the angular errors -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

/-- Summary of the mean-square information. Here x is the cosine
coefficient, D is the norm above band two, Y is the norm in bands
one and two. H and P are the norms of the error and its derivative. -/
structure Errors (x D Y H P : ℝ) : Prop where
  dn : 0 ≤ D
  yn : 0 ≤ Y
  hn : 0 ≤ H
  pn : 0 ≤ P
  mass : H^2 = Y^2+D^2
  rough : H^2 ≤ 0.56
  gap : 4*H^2-1.5*x^2+5*D^2 ≤ P^2
  proj : 1.18487*|x| ≤ 0.61*D+1.092*H^2+0.0002184+0.0055*H
  energy : P^2 ≤ 0.0172+2.184*H^2+0.011*H

namespace Errors
variable {x D Y H P : ℝ} (b : Errors x D Y H P)
include b

theorem first : |x| ≤ 0.52*D+0.93*H^2+0.004 := by
  have l : H ≤ 0.75 := le_trans (le_abs_self _) (abs_le_of_sq_le_sq
    (by linarith only [b.rough]) (by norm_num))
  linarith only [l,b.proj,b.dn,sq_nonneg H]

theorem loss : 1.5*x^2 ≤ 5*D^2+1.5*(H^2+0.005)^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) b.first 2
  rw [sq_abs] at h
  linarith only [h,sq_nonneg (2.1*D-0.35*(H^2+0.005)),sq_nonneg D,
    sq_nonneg H,sq_nonneg (H^2),b.dn]
end Errors

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Errors
variable {x D Y H P : ℝ} (b : Errors x D Y H P)
include b

theorem small : H^2 ≤ 0.011 := by
  by_contra! h
  linarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr b.rough),
    h,sq_nonneg (H-0.1),b.gap,b.energy,b.loss]

theorem angle : H ≤ 0.105 :=
  (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith only [b.small]) (by norm_num))

theorem derivative : P ≤ 0.206 :=
  (le_abs_self _).trans (abs_le_of_sq_le_sq
    (by linarith only [b.small,b.angle,b.energy]) (by norm_num))

theorem improved : 1.5*x^2 ≤ D^2+0.05*H^2+0.0001 := by
  have h : |x| ≤ 0.52*D+0.93*H^2+0.0007 := by
    linarith only [b.angle,b.dn,sq_nonneg H,b.proj]
  have s := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at s
  linarith only [s,sq_nonneg (0.76*D-0.96*(H^2+0.001)),sq_nonneg D,
    sq_nonneg H,b.dn,mul_le_mul_of_nonneg_right b.small (sq_nonneg H)]

end Errors

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Errors
variable {x D Y H P : ℝ} (b : Errors x D Y H P)
include b

theorem weighted :
    0.21*H^2+0.8*D*Y+0.8*D^2 ≤ 0.175*(P^2+0.0001) := by
  linarith only [b.improved,b.gap,b.mass,sq_nonneg (0.69*Y-0.58*D),
    sq_nonneg D,sq_nonneg Y]

theorem close {W : ℝ}
    (w : W ≤ 0.21*H^2+0.8*D*Y+0.8*D^2)
    (e : P^2 ≤ 0.0172+2.184*W+0.728*0.4*H^2+0.011*H) : P < 0.19 := by
  by_contra! h
  linarith only [w,e,b.weighted,b.small,b.angle,
    pow_le_pow_left₀ (by norm_num) h 2]

end Errors

theorem small_raw {f : ℝ → ℝ} (e : rms f < 0.19) : raw f ≤ 0.477 := by
  have l : raw f^2 ≤ 6.2832*0.19^2 := by
    rw [rscale]
    exact mul_le_mul tu (pow_le_pow_left₀ (rn _) e.le 2) (sq_nonneg _) (by norm_num)
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith only [l]) (by norm_num))

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem initial_budget {z E Q U R X : ℝ}
    (z0 : z ≤ 0) (gap : 4*Q^2 ≤ E-z^2/2) (cap : E ≤ 2.865)
    (large : 2 ≤ Q^2+z^2/2)
    (bound : R ≤ Q+U) (tail : U ≤ 0.067) (rn0 : 0 ≤ R)
    (split : X = R^2+(z+2.36974)^2/2) : X ≤ 0.56 := by
  have p : -2.4 ≤ z := by
    by_contra! h
    linarith only [sq_nonneg Q,gap,cap,pow_le_pow_left₀
      (show (0:ℝ) ≤ 2.4 by norm_num) (show 2.4 ≤ -z by linarith) 2]
  have q : z ≤ -1.85 := by
    by_contra! h
    linarith only [gap,cap,large,pow_le_pow_left₀ (neg_nonneg.mpr z0)
      (show -z ≤ 1.85 by linarith) 2]
  have a : Q ≤ 0.54 :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq
      (by linarith only [gap,cap,large]) (by norm_num))
  have t : R ≤ 0.607 := by linarith
  linarith only [split,pow_le_pow_left₀ rn0 t 2,
    mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q),q]

theorem budget {E : ℝ} (h : tau*E ≤ 18) : E ≤ 2.86489 := by
  apply le_of_mul_le_mul_left _ tp
  linarith only [tl,h]

theorem stress_budget {E : ℝ} (h : E ≤ 2.86489) :
    E-2.8481312674+2*2.184*0.0001 ≤ 0.0172 := by linarith

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.Errors.first
#print axioms ClosedSimilarity.Turning.Errors.loss
#print axioms ClosedSimilarity.Turning.Errors.small
#print axioms ClosedSimilarity.Turning.Errors.improved
#print axioms ClosedSimilarity.Turning.Errors.weighted
#print axioms ClosedSimilarity.Turning.Errors.close
#print axioms ClosedSimilarity.Turning.small_raw
#print axioms ClosedSimilarity.Turning.initial_budget
#print axioms ClosedSimilarity.Turning.budget
#print axioms ClosedSimilarity.Turning.stress_budget
