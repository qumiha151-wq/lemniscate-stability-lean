import SolitonClassification.Limits.AveragingLimit

/-! # Complex-valued observables and rotation-equivariant phase averages -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Averaging
variable {ι : Type} {l : Filter ι} {θ : ι → ℝ → ℝ}

abbrev Signal := C(AddCircle cycle,ℂ)
def value (F : Signal) (t : ℝ) := F t
def embed := ContinuousLinearMap.compLeftContinuous ℝ (AddCircle cycle) Complex.ofRealCLM
def project (g : ℂ →L[ℝ] ℝ) :=
  ContinuousLinearMap.compLeftContinuous ℝ (AddCircle cycle) g
def pair (f g : Wave) : Signal := embed f+Complex.I • embed g

theorem pair_at (f g : Wave) (t : ℝ) :
    value (pair f g) t=(atPhase f t:ℂ)+(atPhase g t:ℂ)*Complex.I := by
  rw [mul_comm _ Complex.I];rfl

def mean (F : Signal) : ℂ := (avg (project Complex.reCLM F):ℂ)+
  (avg (project Complex.imCLM F):ℂ)*Complex.I

theorem mean_c : Continuous mean := by unfold mean;fun_prop

theorem re_mean (F : Signal) : (mean F).re=avg (project Complex.reCLM F) := by simp [mean]
theorem im_mean (F : Signal) : (mean F).im=avg (project Complex.imCLM F) := by simp [mean]

theorem mean_pair (f g : Wave) : mean (pair f g)=(avg f:ℂ)+(avg g:ℂ)*Complex.I := by
  have h : project Complex.reCLM (pair f g)=f := by
    apply wave_ext
    intro t
    change (value (pair f g) t).re=_
    simp [pair_at]
  have k : project Complex.imCLM (pair f g)=g := by
    apply wave_ext
    intro t
    change (value (pair f g) t).im=_
    simp [pair_at]
  rw [mean,h,k]

theorem mean_spin (a : ℂ) (F : Signal) : mean (a • F)=a*mean F := by
  have h : project Complex.reCLM (a • F)=
      a.re • project Complex.reCLM F-a.im • project Complex.imCLM F := rfl
  have k : project Complex.imCLM (a • F)=
      a.re • project Complex.imCLM F+a.im • project Complex.reCLM F := rfl
  apply Complex.ext
  · rw [re_mean,h,map_sub,map_smul,map_smul,Complex.mul_re,re_mean,im_mean];rfl
  rw [im_mean,k,map_add,map_smul,map_smul,Complex.mul_im,re_mean,im_mean];rfl

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.pair_at
#print axioms ClosedSimilarity.Limits.Selected.Averaging.mean_c
#print axioms ClosedSimilarity.Limits.Selected.Averaging.mean_pair
#print axioms ClosedSimilarity.Limits.Selected.Averaging.mean_spin
