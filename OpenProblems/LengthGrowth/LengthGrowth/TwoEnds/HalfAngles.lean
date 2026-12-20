import LengthGrowth.TwoEnds.SmoothArc

/-! # Tangent angle normalized at the right seam, on both reflected pieces -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

variable {u : ℝ → ℝ} {d : ℝ}


def rate (M L : ℝ) := (M+L)/2

def azimuth (M L : ℝ) (k : ℝ → ℝ) (x : ℝ) :=
  ∫ y in (2:ℝ)..x, rate M L * doubled M L k y

theorem azimuth_d (c : Continuous (doubled M L k)) (x : ℝ) :
    HasDerivAt (azimuth M L k) (rate M L * doubled M L k x) x := by
  have i : Continuous (fun y => rate M L * doubled M L k y) := continuous_const.mul c
  exact intervalIntegral.integral_hasDerivAt_right (i.intervalIntegrable 2 x)
    (i.stronglyMeasurableAtFilter _ _) i.continuousAt

theorem across_integral (M L : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ y in a..b, rate M L * f (across M L y)) =
      ∫ s in across M L a..across M L b, f s := by
  rw [intervalIntegral.integral_const_mul]
  simpa only [across,rate,smul_eq_mul,sub_eq_add_neg] using
    intervalIntegral.smul_integral_comp_mul_add (a:=a) (b:=b) f ((M+L)/2) (-M)

theorem azimuth_left {x : ℝ} (i : x ∈ Icc (0:ℝ) 2) :
    azimuth M L k x = -phase L k (across M L x) := by
  have j : across M L 2 = L := by unfold across; ring
  have e : EqOn (fun y => rate M L*doubled M L k y) (fun y => rate M L*k (across M L y))
      (uIcc x 2) := by
    rw [uIcc_of_le i.2]
    intro y h
    dsimp only [doubled]
    rw [folded_left (show y ∈ Icc (0:ℝ) 2 from ⟨i.1.trans h.1,h.2⟩)]
    rfl
  rw [azimuth,intervalIntegral.integral_symm,intervalIntegral.integral_congr e,
    across_integral,j,Join.phase]

theorem fold_swap {x : ℝ} (i : x ∈ Icc (2:ℝ) 4) : folded f x = folded f (4-x) := by
  rw [folded_left (show 4-x ∈ Icc (0:ℝ) 2 by constructor <;> linarith [i.1,i.2])]
  rcases i.2.eq_or_lt with e|e
  · rw [e,sub_self,show folded f 4 = folded f 0 by simpa using folded_period f 0]
    exact folded_left (by norm_num)
  exact folded_right ⟨i.1,e⟩

theorem azimuth_right {x : ℝ} (i : x ∈ Icc (2:ℝ) 4) :
    azimuth M L k x = -azimuth M L k (4-x) := by
  let F := fun y => rate M L*doubled M L k y
  have e : EqOn F (fun y => F (4-y)) (uIcc 2 x) := by
    rw [uIcc_of_le i.1]
    intro y j
    exact congrArg (rate M L * ·) (fold_swap ⟨j.1,j.2.trans i.2⟩)
  unfold azimuth
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_comp_sub_left,
    show (4:ℝ)-2=2 by norm_num,intervalIntegral.integral_symm]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.azimuth_d
#print axioms LengthGrowth.TwoEnds.azimuth_left
#print axioms LengthGrowth.TwoEnds.azimuth_right
