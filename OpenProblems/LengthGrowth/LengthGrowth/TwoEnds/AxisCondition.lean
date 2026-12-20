import LengthGrowth.TwoEnds.SignedCurve
import LengthGrowth.TwoEnds.SmallClosure

/-! # Intrinsic closure is equivalent to a common affine reflection axis for every choice of origin -/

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

open Frame.Turning

variable {α x₀ y₀ : ℝ}

def OnAxis (n : ℤ) (M L : ℝ) (k : ℝ → ℝ) (α x₀ y₀ : ℝ) : Prop :=
  angle k α L - angle k α (-M) = n*π ∧
    point k α x₀ y₀ L ∈ axis (angle k α (-M)) (along k α x₀ y₀ (-M))

theorem axis_iff (c : Continuous k) (n : ℤ) (M L α x₀ y₀ : ℝ) :
    OnAxis n M L k α x₀ y₀ ↔ Matched n M L k := by
  unfold OnAxis Matched
  have e : angle k α L - angle k α (-M) = bend L k - bend (-M) k := by
    unfold angle
    ring
  rw [← e]
  apply and_congr_right
  intro h
  have z : angle k α L = angle k α (-M)+n*π := by linarith
  have u : cos (n*π) ≠ 0 := by rw [cos_int_mul_pi]; exact zpow_ne_zero _ (by norm_num)
  let P := point k α x₀ y₀ L
  change dot (angle k α (-M)) P.1 P.2 = along k α x₀ y₀ (-M) ↔ _
  rw [← mul_right_inj' u,← dot_shift,← z]
  change along k α x₀ y₀ L = _ ↔ _
  rw [along_eq c,along_eq c,z,dot_shift,mul_add,add_right_inj]

theorem OnAxis.joins (h : OnAxis n M L k α x₀ y₀) :
    let τ := angle k α (-M)
    let d := along k α x₀ y₀ (-M)
    Frame.Turning.reflect τ d (point k α x₀ y₀ L) = point k α x₀ y₀ L ∧
    Frame.Turning.reflect τ d (point k α x₀ y₀ (-M)) = point k α x₀ y₀ (-M) :=
  ⟨reflect_join h.2,reflect_join rfl⟩

theorem cut_continuous (ha : Matching.Front a) (m : 1 ≤ M) (l : 1 ≤ L) :
    Continuous (Inflections.joinedCut a M L) := by
  apply Continuous.if_le (truncated_cont a L) ((truncated_cont a M).comp continuous_id.neg).neg
    continuous_const continuous_id
  intro x i
  change 0 = x at i
  subst x
  simp [truncated,ha.origin.1,core_one l (by linarith : 0 ≤ L/8),
    core_one m (by linarith : 0 ≤ M/8)]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.axis_iff
#print axioms LengthGrowth.TwoEnds.OnAxis.joins
#print axioms LengthGrowth.TwoEnds.cut_continuous
