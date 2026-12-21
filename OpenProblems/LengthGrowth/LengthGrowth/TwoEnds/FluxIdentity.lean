import LengthGrowth.TwoEnds.FluxSupports

/-! # Exact primitive identity, including the center product and the moving tail -/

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

theorem split_integral (a : Profile) (hl : 1 ≤ l) (hb : |b| * Join.bound ≤ 1/2)
    (hv : Continuous V) (hw : Continuous W) (s : ℝ) :
    let K := truncated a l
    (∫ r in (0:ℝ)..s, density (K r) (deriv K r) (V r) (W r) (jac l b r)) =
      (∫ r in (0:ℝ)..s, deriv K r ^ 2 + (1 - K r^4)/2) +
      (∫ r in (0:ℝ)..s, 2*deriv K r*W r - 2*K r^3*V r) +
      (∫ r in (0:ℝ)..s, squarePart (K r) (V r) (W r) (jac l b r)) +
      (∫ r in (0:ℝ)..s, stretchPart (V r) (change 1 l b r)) := by
  intro K
  have c : Continuous K := (truncated_smooth a l).continuous
  have d : Continuous (deriv K) := (truncated_smooth a l).continuous_deriv (by simp)
  have f : Continuous (fun r => deriv K r ^ 2 + (1 - K r^4)/2) := by fun_prop
  have g : Continuous (fun r => 2*deriv K r*W r - 2*K r^3*V r) := by fun_prop
  have p := square_cont hl hb c hv hw
  have q : Continuous (fun r => stretchPart (V r) (change 1 l b r)) :=
    (continuous_const.mul (change_cont 1 l b)).mul hv
  erw [← intervalIntegral.integral_add (f.intervalIntegrable _ _) (g.intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((f.add g).intervalIntegrable _ _) (p.intervalIntegrable _ _),
    ← intervalIntegral.integral_add (((f.add g).add p).intervalIntegrable _ _) (q.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro r _
  exact split_density _ _ _ _ _ (separate a hl b r)

theorem identity (h : Matching.Front a) (hl : 1 ≤ l) (hb : |b| * Join.bound ≤ 1/2)
    (hv : Continuous V) (hw : Continuous W) (hd : ∀ x ∈ Ioo 0 s, HasDerivAt V (W x) x)
    (hs : 0 ≤ s) :
    let K := truncated a l
    flux K V W l b s = anchoredG K s + linearPart K V W s +
      purePart K V W l b s + outerPart K V W l b s := by
  dsimp only
  erw [flux,split_integral a hl hb hv hw s,split_contact _ _ _ _ _ (separate a hl b s),
    ← linear_contact (truncated_smooth a l) (mixed_truncated h hl).1 hv hw hd hs,
    purePart,outerPart,anchoredG,Quarter.G]
  simp only [jac]
  ring

end Chart
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Chart.split_integral
#print axioms LengthGrowth.TwoEnds.Motion.Chart.identity
