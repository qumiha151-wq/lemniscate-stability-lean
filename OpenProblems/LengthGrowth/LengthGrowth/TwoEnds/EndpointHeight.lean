import LengthGrowth.TwoEnds.ArcMotion

/-! # A vertical translation removes the left endpoint force at positive times -/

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


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

def elevation (t : ℝ) :=
  -exp (-(t/2)) * ∫ r in (1:ℝ)..t, exp (r/2)*M.bendForce r 0

@[simp] theorem elevation_one : M.elevation 1 = 0 := by simp [elevation]

theorem Solution.force_at_zero (h : M.Solution) :
    ContinuousOn (fun r => M.bendForce r 0) (Ioi 0) := by
  intro r hr
  have hr' : 0 < r := hr
  have hn : r ∈ Ioo (r/2) (r+1) := ⟨half_lt_self hr',lt_add_one r⟩
  have c : ContinuousOn (fun u => M.bendForce u 0) (Icc (r/2) (r+1)) :=
    (h.force_cont M (half_pos hr') (hn.1.trans hn.2).le).comp
      (f := fun u => (u,0)) (continuous_id'.prodMk continuous_const).continuousOn
      (fun _ hu => ⟨hu,left_mem_Icc.mpr zero_le_one⟩)
  exact (c.continuousAt (Icc_mem_nhds hn.1 hn.2)).continuousWithinAt

theorem Solution.elevation_time (h : M.Solution) (ht : 0 < t) :
    HasDerivAt M.elevation (-M.bendForce t 0 - M.elevation t/2) t := by
  have c : ContinuousOn (fun r => exp (r/2)*M.bendForce r 0) (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_id'.div_const _)).continuousOn.mul (h.force_at_zero M)
  have j : uIcc (1:ℝ) t ⊆ Ioi 0 := fun _ hy => (lt_min zero_lt_one ht).trans_le hy.1
  have p := intervalIntegral.integral_hasDerivAt_right (c.mono j).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Ioi t ht) (c.continuousAt (Ioi_mem_nhds ht))
  apply ((((hasDerivAt_id' t).div_const 2).neg.exp.neg).mul p).congr_deriv
  simp only [elevation,Pi.neg_apply,exp_neg]
  field_simp
  ring

def height (t z : ℝ) := M.Y t z + M.elevation t

theorem Solution.height_time (h : M.Solution) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => M.height r z)
      (-M.bendForce t z * cos (M.angle t z) + M.B t z * sin (M.angle t z) - M.height t z/2) t := by
  apply ((h.Y_time M ht hz).add (h.elevation_time M ht)).congr_deriv
  simp only [dY,height]
  ring

theorem Regular.height_space (k : M.Regular) (t z : ℝ) :
    HasDerivAt (M.height t) (M.width t*sin (M.angle t z)) z :=
  (k.spatial_Y M t z).add_const _

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.height_time
