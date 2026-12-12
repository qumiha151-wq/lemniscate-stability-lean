import SolitonClassification.CrossingTail

noncomputable section
open Real MeasureTheory
namespace ClosedSimilarity.CrossingSeries
open LowBending.ClosedFrenetCurve

private theorem double (t : ℝ) : cos (2*t) = 1-2*sin t^2 := by
  linarith only [cos_two_mul t,sin_sq_add_cos_sq t]

private theorem endpoints : 0.73 < cos 0.752 ∧ cos 0.961 < 0.573 := by
  constructor
  · have h := abs_le.mp (sin_bound (by norm_num : |(0.376:ℝ)| ≤ 1))
    norm_num at h
    have l : |sin 0.376| ≤ 0.3674 := by rw [abs_le]; constructor <;> linarith
    have e := double 0.376
    rw [show (2:ℝ)*0.376 = 0.752 by norm_num] at e
    have b := pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs] at b
    linarith only [b,e]
  · have l : (0.2379:ℝ) ≤ sin 0.24025 := by
      linarith only [sin_gt_sub_cube (by norm_num : (0:ℝ)<0.24025)]
    have e := double 0.24025
    rw [show (2:ℝ)*0.24025 = 0.4805 by norm_num] at e
    have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.2379) l 2
    have cs : cos 0.4805 ≤ 1-2*0.2379^2 := by linarith only [e,b]
    have cp := cos_pos_of_mem_Ioo (x:=0.4805) ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩
    have hi := pow_le_pow_left₀ cp.le cs 2
    have f := cos_two_mul 0.4805
    rw [show (2:ℝ)*0.4805 = 0.961 by norm_num] at f
    linarith only [hi,f]

theorem crossing_radians {a β : ℝ} (ha : π/2 < a) (ap : a < π)
    (_hp : 0 < β) (hb : β < π) (span : π-β/2 ≤ a)
    (action : 2*zeroTurnAction a + 2*(∫ t in π-β/2..a, √(cos t-cos a)) ≤ 3*√(π*(-cos a))) :
    1.504 < β ∧ β < 1.922 := by
  obtain ⟨l,m,r⟩ := crossing_window ha ap (by linarith) span action
  rw [cos_pi_sub,neg_neg] at l m
  obtain ⟨cl,cr⟩ := endpoints
  constructor
  · by_contra! small
    have h := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ β/2)
      (by linarith [pi_gt_three] : 0.752 ≤ π) (by linarith)
    linarith only [m,r,cl,h]
  · by_contra! large
    have h := cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 0.961)
      (by linarith : β/2 ≤ π) (by linarith)
    linarith only [h,l,cr]

end ClosedSimilarity.CrossingSeries
#print axioms ClosedSimilarity.CrossingSeries.crossing_radians
