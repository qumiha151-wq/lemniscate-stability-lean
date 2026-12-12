import LengthGrowth.ActualFlow.ReadGap
import LengthGrowth.ActualFlow.ScaleIntegral
import LengthGrowth.ActualFlow.ScaleEndIntegral

/-! Measurability on a fixed slice uses the continuity of the primitive
kernel and the three spatial derivatives in the differential part. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

variable {a : Profile} {L b : ℝ} {v : ℝ → ℝ}

private theorem smooth_kernel_joint (a : Profile) : Continuous (Function.uncurry (smoothKernel a)) := by
  have hk := a.smooth.1.continuous
  have hp := a.smooth.2.1.continuous
  have hf := a.smooth.2.2.1.continuous
  change Continuous (fun p : ℝ × ℝ => smoothKernel a p.1 p.2)
  unfold smoothKernel
  rw [a.k_second, a.k_first]
  fun_prop

private theorem lower_action_meas {d : ℝ → ℕ → ℝ} {J : ℝ → ℝ → ℝ}
    (hd : ∀ i, Continuous (fun x => d x i)) (hJ : Continuous (Function.uncurry J))
    (hv : Continuous v) (h₁ : MemLp (deriv v) 2 (endMeasure L))
    (h₂ : MemLp (iteratedDeriv 2 v) 2 (endMeasure L)) :
    AEStronglyMeasurable (fun x => lowerAction (d x) (J x) v x) (endMeasure L) := by
  have hi : Continuous (fun x => ∫ y in (0:ℝ)..x, J x y * v y) :=
    (moving_integral (f := fun x y => J x y * v y) (hJ.mul (hv.comp continuous_snd))).comp
      (continuous_id'.prodMk continuous_id')
  exact ((((hd 2).aestronglyMeasurable.mul h₂.1).add
    ((hd 1).aestronglyMeasurable.mul h₁.1)).add
    ((hd 0).mul hv).aestronglyMeasurable).add hi.aestronglyMeasurable

theorem scale_gap_slice_meas (h : Matching.Front a) (hL : 1 ≤ L) (hb : |b| ≤ 1/2)
    (hv : Continuous v) (h₁ : MemLp (deriv v) 2 (endMeasure L))
    (h₂ : MemLp (iteratedDeriv 2 v) 2 (endMeasure L))
    (h₄ : MemLp (iteratedDeriv 4 v) 2 (endMeasure L)) :
    AEStronglyMeasurable (scaleGap a L b v) (endMeasure L) := by
  have hk := smooth_kernel_joint a
  have hc := (core_smooth L).continuous
  have hd : Continuous (Function.uncurry (dilatedKernel a L b)) :=
    continuous_const.mul (hk.comp ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)))
  have hs : AEStronglyMeasurable (scaledLower a L b v) (endMeasure L) :=
    lower_action_meas (d := scaledRow a L b) (fun j => continuous_const.mul
      ((row_regular h j).1.continuous.comp (continuous_const.mul continuous_id'))) hd hv h₁ h₂
  have ht : AEStronglyMeasurable (cutLower a L v) (endMeasure L) :=
    lower_action_meas (d := fun x j => core L x * row a j x)
      (J := fun x y => core L x * smoothKernel a x y)
      (fun j => hc.mul (row_regular h j).1.continuous)
      ((hc.comp continuous_fst).mul hk) hv h₁ h₂
  have hh : AEStronglyMeasurable (highChange a L b v) (endMeasure L) :=
    ((h₄.1.const_mul _).sub (h₂.1.const_mul _)).sub (h₁.1.const_mul _)
  apply (hh.add (hs.sub ht)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (gap_formula_any h hL hb v hx.1.le).symm

#print axioms scale_gap_slice_meas
end LengthGrowth.RotatingFront.Rows.Join
