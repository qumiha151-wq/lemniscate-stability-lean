import LengthGrowth.ActualFlow.RowsReal
import LengthGrowth.ActualFlow.RowsPerturbation
import LengthGrowth.ActualFlow.RowsKernel

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows
open Quarter

private theorem real_mul (x : ℝ) (v : ℂ) :
    Complex.ofReal ((x : ℂ) * v).re = (x : ℂ) * Complex.ofReal v.re := by
  simp [Complex.mul_re]

/-- The product of an L² row and an L² input is integrable, so projecting
its Bochner integral to the real subspace commutes with integration. -/
private theorem real_integral {k : ℝ → ℝ} (hk : MemLp (fun t => (k t : ℂ)) 2 half) (g : H) :
    Complex.ofReal (∫ t, (k t : ℂ) * g t ∂half).re =
      ∫ t, (k t : ℂ) * realH g t ∂half := by
  have hi : Integrable (fun t => (k t : ℂ) * g t) half := hk.integrable_mul (Lp.memLp g)
  let P := Complex.ofRealCLM.comp Complex.reCLM
  change P (∫ t, (k t : ℂ) * g t ∂half) = _
  rw [← P.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [realH_ae g] with t ht
  rw [ht]
  exact real_mul _ _

theorem real_far (w : ℝ) (d : D) : realH (farL w d) = farL w (realD d) := by
  apply Lp.ext
  filter_upwards [realH_ae (farL w d),far_ae d w,far_ae (realD d) w,
    realH_ae (d.val 0),realH_ae (d.val 1),realH_ae (d.val 2),realH_ae (d.val 4)]
    with s he hf hg h₀ h₁ h₂ h₄
  simp only [he,hf,hg,realD_val,h₀,h₁,h₂,h₄,Complex.sub_re,Complex.ofReal_sub,
    Complex.neg_re,Complex.ofReal_neg,real_mul]
  rw [show (5/2:ℂ) = ((5/2:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num]
  simp only [real_mul]

theorem real_perturbation {a : Profile} {K : D →L[ℂ] H} (h : Matching.Front a)
    (hk : Realization a K) (d : D) : realH (K d) = K (realD d) := by
  obtain ⟨w,_,hw⟩ := l2_rows (complex_kernel h.localized)
  apply Lp.ext
  filter_upwards [realH_ae (K d),hk.action d,hk.action (realD d),hw,
    realH_ae (d.val 0),realH_ae (d.val 1),realH_ae (d.val 2)] with s he hf hg hs h₀ h₁ h₂
  have row : MemLp (fun t => (integralKernel a.k (s,t) : ℂ)) 2 half :=
    (Lp.memLp (w s)).ae_eq hs
  have hint := real_integral (k:=fun t => integralKernel a.k (s,t)) row (d.val 0)
  simp only [he,hf,hg,defect,localPart,realD_val,h₀,h₁,h₂,Complex.add_re,
    Complex.ofReal_add,real_mul,hint]

/-- The real-part projections on the graph and forcing spaces intertwine
the full complex realization of the stationary linearization. -/
theorem real_linearization {a : Profile} {K : D →L[ℂ] H} (h : Matching.Front a)
    (hk : Realization a K) (d : D) :
    realH ((farL a.w + K) d) = (farL a.w + K) (realD d) := by
  change realH (farL a.w d + K d) = farL a.w (realD d) + K (realD d)
  rw [map_add,real_far,real_perturbation h hk]

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.real_linearization
