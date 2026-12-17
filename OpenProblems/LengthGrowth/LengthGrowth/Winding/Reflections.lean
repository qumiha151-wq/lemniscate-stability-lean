import LengthGrowth.Winding.Lower

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {f g : ℂ → ℝ}

def pair (f g : ℂ → ℝ) (w : ℂ) := (f w + g w)/2

/-- Average over both choices of sign of each coordinate. -/
def reflect (f : ℂ → ℝ) :=
  pair (pair f (fun w => f (-conj w))) (pair (fun w => f (conj w)) (fun w => f (-w)))

theorem Test.pairwise (hf : Test f) (hg : Test g) : Test (pair f g) := by
  intro z w
  unfold pair
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hf z w),abs_le.mp (hg z w)]

theorem Test.negative (hf : Test f) : Test (fun z => f (-z)) := by
  intro z w
  simpa only [neg_sub_neg,norm_sub_rev w z] using hf (-z) (-w)

theorem Test.conjugate (hf : Test f) : Test (fun z => f (conj z)) := by
  intro z w
  simpa only [← map_sub,norm_conj] using hf (conj z) (conj w)

theorem Test.reflected (hf : Test f) : Test (reflect f) :=
  (hf.pairwise hf.negative.conjugate).pairwise (hf.conjugate.pairwise hf.negative)

theorem circle_re (x : ℝ) : (circle x).re = Real.sin x := by
  simp only [circle,spin,mul_neg,neg_re,mul_I_re,exp_ofReal_mul_I_im,neg_neg]

theorem circle_im (x : ℝ) : (circle x).im = -Real.cos x := by
  simp only [circle,spin,mul_neg,neg_im,mul_I_im,exp_ofReal_mul_I_re]

theorem uniform_pair (hf : Test f) (hg : Test g) :
    uniform (pair f g) = (uniform f + uniform g)/2 := by
  have hc : Continuous (fun x => f (circle x)) := hf.cont.comp circle_cont
  have hd : Continuous (fun x => g (circle x)) := hg.cont.comp circle_cont
  unfold uniform pair
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _)]
  ring

theorem uniform_turn {r : ℂ → ℂ} (f : ℂ → ℝ) (a : ℝ)
    (h : ∀ x, r (circle x) = circle (a-x)) :
    uniform (fun z => f (r z)) = uniform f := by
  have p : Function.Periodic (fun s => f (circle s)) (2*Real.pi) := circle_period.comp f
  unfold uniform
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_left (fun s => f (circle s)) a,sub_zero]
  have e := p.intervalIntegral_add_eq (a-2*Real.pi) 0
  rw [sub_add_cancel,zero_add] at e
  rw [e]

theorem uniform_x (f : ℂ → ℝ) : uniform (fun z => f (-conj z)) = uniform f := by
  apply uniform_turn (r := fun z => -conj z) f 0
  intro x
  apply Complex.ext <;> simp [circle_re,circle_im]

theorem uniform_y (f : ℂ → ℝ) : uniform (fun z => f (conj z)) = uniform f := by
  apply uniform_turn (r := fun z => conj z) f Real.pi
  intro x
  apply Complex.ext <;> simp [circle_re,circle_im,Real.sin_pi_sub,Real.cos_pi_sub]

theorem uniform_neg (f : ℂ → ℝ) : uniform (fun z => f (-z)) = uniform f := by
  have e := (uniform_y (fun z => f (-conj z))).trans (uniform_x f)
  simpa using e

theorem Test.reflect_mean (hf : Test f) : uniform (reflect f) = uniform f := by
  unfold reflect
  rw [uniform_pair (hf.pairwise hf.negative.conjugate) (hf.conjugate.pairwise hf.negative),
    uniform_pair hf hf.negative.conjugate, uniform_pair hf.conjugate hf.negative,
    uniform_neg,uniform_x,uniform_y]
  ring

theorem reflect_defect : reflect defect = defect := by
  funext w
  simp only [reflect,pair,defect,norm_neg,norm_conj]
  ring

theorem reflect_re : reflect (fun w => w.re) = 0 := by
  funext w
  simp [reflect,pair]

theorem reflect_im : reflect (fun w => w.im) = 0 := by
  funext w
  simp [reflect,pair]

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Test.reflected
#print axioms LengthGrowth.Winding.Test.reflect_mean
#print axioms LengthGrowth.Winding.reflect_defect
#print axioms LengthGrowth.Winding.reflect_re
#print axioms LengthGrowth.Winding.reflect_im
