import LengthGrowth.TwoEnds.FluxLinear

/-! # The boundary part of the primitive cannot reach the nonconstant core -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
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


namespace Chart
variable {b j z r : ℝ} {K V W : ℝ → ℝ}

theorem outer_zero (hl : 1 ≤ l) (K V W : ℝ → ℝ) (b : ℝ)
    (hs : s ∈ Icc 0 (11*l/20)) : outerPart K V W l b s = 0 := by
  have v (x : ℝ) (hx : x ≤ 11*l/20) : change 1 l b x = 0 := by
    simp [change,cutoff_out hl (.inl hx) (by decide : 0 < 1)]
  have e : (∫ r in (0:ℝ)..s, stretchPart (V r) (change 1 l b r)) =
      ∫ _r in (0:ℝ)..s, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    intro x hx
    simp [stretchPart,v x (hx.2.trans hs.2)]
  simp [outerPart,e,contact,jac,v s hs.2]

theorem isolated (a : Profile) (hl : 1 ≤ l) (V W : ℝ → ℝ) (b : ℝ) (hs : 0 ≤ s) :
    deriv (truncated a l) s * outerPart (truncated a l) V W l b s = 0 := by
  by_cases he : s ≤ 11*l/20
  · rw [outer_zero hl _ _ _ b ⟨hs,he⟩,mul_zero]
  rw [← iteratedDeriv_one,flat_jet a hl (by linarith : l/5 < s) (by decide),zero_mul]

theorem change_cont (i : ℕ) (l b : ℝ) : Continuous (change i l b) :=
  continuous_const.mul ((contDiff_infty.mp (cutoff_smooth l) i).continuous_iteratedDeriv' i)

theorem inverse_cont (hl : 1 ≤ l) (hb : |b| * Join.bound ≤ 1/2) :
    Continuous (fun s => (jac l b s)⁻¹) :=
  (continuous_const.add (change_cont 1 l b)).inv₀
    (fun s => ((by norm_num : (0:ℝ) < 1/2).trans_le (positive hl hb s)).ne')

theorem square_cont (hl : 1 ≤ l) (hb : |b| * Join.bound ≤ 1/2)
    (hk : Continuous K) (hv : Continuous V) (hw : Continuous W) :
    Continuous (fun s => squarePart (K s) (V s) (W s) (jac l b s)) := by
  have p : Continuous (jac l b) := continuous_const.add (change_cont 1 l b)
  exact ((inverse_cont hl hb).mul (hw.pow 2)).sub (((hv.pow 2).mul (show
    Continuous (fun s => potential (K s) (V s)) by unfold potential; fun_prop)).mul p)

end Chart
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Chart.isolated
#print axioms LengthGrowth.TwoEnds.Motion.Chart.square_cont
