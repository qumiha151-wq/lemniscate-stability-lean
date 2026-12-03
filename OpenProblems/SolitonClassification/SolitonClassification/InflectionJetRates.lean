import SolitonClassification.JetSupportMeasurements

noncomputable section
namespace ClosedSimilarity.JetSampling
variable {a b L : ℝ} (u : PeriodicSupportProfile a b L)

theorem rotation_at_inflection (s : ℝ) (h0 : sample u s 0=0) : b= -sample u s 3 := by
  change u.k s=0 at h0
  simp only [sample,eval3,coordinate3,h0]
  ring

theorem simple_rate (s : ℝ) (h0 : sample u s 0=0) (h1 : sample u s 1≠0) :
    a=(sample u s 5+3*sample u s 1^3-sample u s 2*(sample u s 4/sample u s 1))/(2*sample u s 1) := by
  have ht:=(div_eq_iff h1).mpr (by rw [transverse1 u s h0]; ring : sample u s 4=transverse u s*sample u s 1)
  rw [ht]
  apply (eq_div_iff (mul_ne_zero (by norm_num) h1)).mpr
  change u.k s=0 at h0
  simp only [sample,eval1,eval2,eval5,coordinate1,coordinate2,coordinate5,transverse,h0]
  ring

theorem double_rate (s : ℝ) (h0 : sample u s 0=0) (h1 : sample u s 1=0)
    (h2 : sample u s 2≠0) :
    a=(sample u s 6-sample u s 3*(sample u s 5/sample u s 2))/(3*sample u s 2) := by
  have ht:=(div_eq_iff h2).mpr (by rw [transverse2 u s h0 h1]; ring : sample u s 5=transverse u s*sample u s 2)
  rw [ht]
  apply (eq_div_iff (mul_ne_zero (by norm_num) h2)).mpr
  change u.k s=0 at h0
  simp only [sample,eval1,coordinate1] at h1
  simp only [sample,eval2,eval3,eval6,coordinate2,coordinate3,coordinate6,transverse,h0,h1]
  ring

theorem triple_rate (s : ℝ) (h0 : sample u s 0=0) (h1 : sample u s 1=0)
    (h3 : sample u s 3≠0) : a=sample u s 7/(4*sample u s 3) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) h3)).mpr
  change u.k s=0 at h0
  simp only [sample,eval1,coordinate1] at h1
  simp only [sample,eval3,eval7,coordinate3,coordinate7,h0,h1]
  ring

#print axioms simple_rate
#print axioms double_rate
#print axioms triple_rate
end ClosedSimilarity.JetSampling
