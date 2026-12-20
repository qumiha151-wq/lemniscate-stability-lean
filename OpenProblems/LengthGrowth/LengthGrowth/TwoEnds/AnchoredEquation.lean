import LengthGrowth.TwoEnds.SignedVariation

/-! # Linearizing the signed curvature equation without a parity assumption -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Quarter
variable {u v : ℝ → ℝ}

def anchoredB (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  -deriv (deriv (deriv (deriv u))) s - 5/2 * (u s)^2 * deriv (deriv u) s
    - 3 * u s * (deriv u s)^2 - 1/2 * (u s)^5 + 1/2 * u s + anchoredG u s * deriv u s

def anchoredLinear (u v : ℝ → ℝ) (s : ℝ) :=
  linearized u v s + (u 0 * deriv v 0 - deriv u 0 * v 0) * deriv u s +
    u 0 * deriv u 0 * deriv v s

theorem anchoredB_agrees (h : u 0 = 0) : anchoredB u = B u := by
  funext s
  simp [anchoredB,B,anchoredG,h]

theorem anchoredB_variation (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) (s : ℝ) :
    HasDerivAt (fun t : ℝ => anchoredB (fun r => u r + t * v r) s)
      (anchoredLinear u v s) 0 := by
  have p : ContDiff ℝ 3 (deriv u) := hu.deriv'
  have q : ContDiff ℝ 3 (deriv v) := hv.deriv'
  have r : ContDiff ℝ 2 (deriv (deriv u)) := p.deriv'
  have w : ContDiff ℝ 2 (deriv (deriv v)) := q.deriv'
  have k := affine_at (u s) (v s) 0
  have a := affine_at (deriv u s) (deriv v s) 0
  have b := affine_at (deriv (deriv u) s) (deriv (deriv v) s) 0
  have c := affine_at (deriv (deriv (deriv (deriv u))) s) (deriv (deriv (deriv (deriv v))) s) 0
  have g := anchoredG_variation (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) s
  have m := c.neg.sub (((k.pow 2).const_mul (5/2)).mul b)
  have n := (m.sub ((k.const_mul 3).mul (a.pow 2))).sub ((k.pow 5).const_mul (1/2))
  unfold anchoredB
  simp_rw [line_deriv (hu.of_le (by norm_num)) (hv.of_le (by norm_num)),
    line_deriv (p.of_le (by norm_num)) (q.of_le (by norm_num)),
    line_deriv (r.of_le (by norm_num)) (w.of_le (by norm_num)),
    line_deriv r.deriv' w.deriv']
  apply ((n.add (k.const_mul (1/2))).add (g.mul a)).congr_deriv
  simp only [anchoredLinear,linearized,anchoredVariation,zero_mul,add_zero,Pi.pow_apply]
  unfold anchoredG
  ring

theorem trace_correction (h : u 0 = 0) (v : ℝ → ℝ) (s : ℝ) :
    anchoredLinear u v s = linearized u v s - deriv u s * (deriv u 0 * v 0) := by
  unfold anchoredLinear
  rw [h]
  ring

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.anchoredB_agrees
#print axioms LengthGrowth.TwoEnds.anchoredB_variation
#print axioms LengthGrowth.TwoEnds.trace_correction
