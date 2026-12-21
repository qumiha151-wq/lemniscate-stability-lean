import LengthGrowth.TwoEnds.DrivenGrowth
import LengthGrowth.ActualFlow.SmoothData

/-! # Joint continuity on positive slabs for the reflected arc and its angular lift -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann


variable {j : ℤ}

theorem twin_local {f : ℝ → ℝ → ℝ} {r : ℕ} (h : ArcLocal f)
    (hc : ∀ t, 0 < t → Continuous (twin r (f t))) :
    LoopLocal (fun t => twin r (f t)) := by
  have j : LoopLocal (fun t => arcFold r (f t)) := by
    apply h.fold_cont
    intro t ht
    have c := (hc t ht).comp ((continuous_id' (X := ℝ)).mul_const 2)
    simpa only [Function.comp_def,twin,mul_div_cancel_right₀ _ (two_ne_zero' ℝ)] using c
  intro a T ha hu
  exact (j ha hu).comp (f := fun p : ℝ × ℝ => (p.1,p.2/2))
    (continuous_fst.prodMk (continuous_snd.div_const _)).continuousOn (fun _ hp => ⟨hp.1,trivial⟩)

namespace Data
variable (M : Data)

theorem Aligned.lift_local (h : M.Aligned j) : LoopLocal (M.lift j) := by
  have p : ArcLocal (M.angleRest j) := by
    intro a T ha hT
    exact ((h.toRegular.angle_cont M).sub (continuous_const.mul continuous_snd)).continuousOn
  have c : LoopLocal (fun t => twin 1 (M.angleRest j t)) := by
    apply twin_local p
    intro t ht
    have r : Continuous (fun z : ℝ => j*π*(z/2)) :=
      continuous_const.mul (continuous_id'.div_const 2)
    have v := (h.lift_smooth M ht).continuous.sub r
    simpa only [Pi.sub_def,lift,add_sub_cancel_right] using v
  intro a T ha hT
  exact (c ha hT).add (continuous_const.mul (continuous_snd.div_const _)).continuousOn

theorem Aligned.X_local (h : M.Aligned j) : LoopLocal M.loopX :=
  twin_local (fun _ _ _ _ => (h.toRegular.X_cont M).continuousOn)
    (fun _ ht => (h.smooth M ht).1.continuous)

theorem Aligned.Y_local (h : M.Aligned j) : LoopLocal M.loopY := by
  refine twin_local (r := 0) (f := M.height) ?_ (fun _ ht => (h.smooth M ht).2.continuous)
  intro a T ha hT
  have p : ContinuousOn M.elevation (Icc a T) :=
    fun r hr => (h.toSolution.elevation_time M (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  exact (h.toRegular.Y_cont M).continuousOn.add
    (p.comp continuous_fst.continuousOn (fun _ hx => hx.1))

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.lift_local
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.Y_local
