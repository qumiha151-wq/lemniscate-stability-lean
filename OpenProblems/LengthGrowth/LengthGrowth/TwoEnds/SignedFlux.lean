import LengthGrowth.TwoEnds.AnchoredEquation

/-! # Spatial derivative identities and the curvature flux on an oriented interval -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Quarter
variable {u v : ℝ → ℝ}

def bending (u : ℝ → ℝ) (s : ℝ) := deriv (deriv u) s + u s ^ 3 / 2

def spin (u : ℝ → ℝ) (s : ℝ) := -deriv (bending u) s + u s * anchoredG u s

theorem anchoredG_deriv (h : ContDiff ℝ 2 u) (s : ℝ) :
    HasDerivAt (anchoredG u) (1/2 - u s * bending u s) s := by
  have p : ContDiff ℝ 1 (deriv u) := h.deriv'
  have hu := h.continuous
  have hp := p.continuous
  have c : Continuous (fun r => deriv u r ^ 2 + (1 - u r ^ 4)/2) := by fun_prop
  have a := (h.differentiable (by norm_num) s).hasDerivAt
  have b := (p.differentiable one_ne_zero s).hasDerivAt
  have g := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 s)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  apply (((a.neg.mul b).add g).add_const (u 0 * deriv u 0)).congr_deriv
  simp only [Pi.neg_apply,bending]
  ring

theorem bending_deriv (h : ContDiff ℝ 3 u) :
    deriv (bending u) = fun s => deriv (deriv (deriv u)) s + 3 * (u s)^2 * deriv u s / 2 := by
  have p : ContDiff ℝ 1 (deriv (deriv u)) := h.deriv'.deriv'
  funext s
  have a := (h.differentiable (by norm_num) s).hasDerivAt
  have b := (p.differentiable one_ne_zero s).hasDerivAt
  apply HasDerivAt.deriv
  apply (b.add ((a.pow 3).div_const 2)).congr_deriv
  ring

theorem spin_deriv (h : ContDiff ℝ 4 u) (s : ℝ) : HasDerivAt (spin u) (anchoredB u s) s := by
  have p : ContDiff ℝ 3 (deriv u) := h.deriv'
  have r : ContDiff ℝ 1 (deriv (deriv (deriv u))) := p.deriv'.deriv'
  have a := (h.differentiable (by norm_num) s).hasDerivAt
  have b := (p.differentiable (by norm_num) s).hasDerivAt
  have d := (r.differentiable one_ne_zero s).hasDerivAt
  have g := anchoredG_deriv (h.of_le (by norm_num)) s
  have k := d.add ((((a.pow 2).const_mul 3).mul b).div_const 2)
  unfold spin
  rw [bending_deriv (h.of_le (by norm_num))]
  apply (k.neg.add (a.mul g)).congr_deriv
  simp only [Pi.pow_apply,anchoredB,bending]
  ring

theorem spin_end (h : ContDiff ℝ 3 u) {s : ℝ} (a : deriv u s = 0)
    (b : deriv (deriv (deriv u)) s = 0) :
    spin u s + u s * (-anchoredG u s) = 0 := by
  simp only [spin,bending_deriv h,a,b]
  ring

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.anchoredG_deriv
#print axioms LengthGrowth.TwoEnds.bending_deriv
#print axioms LengthGrowth.TwoEnds.spin_deriv
#print axioms LengthGrowth.TwoEnds.spin_end
