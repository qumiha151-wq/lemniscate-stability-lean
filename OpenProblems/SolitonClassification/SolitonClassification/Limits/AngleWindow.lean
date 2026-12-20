import SolitonClassification.Limits.AngleSlope

/-! # The physical two-root window is nonempty and both crossings are simple -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def bottom := -(K*(offset+slope)^2)/(4*slope)
def edge := -K*offset

theorem window : bottom<edge ∧ edge<0 := by
  have a := slope_pos
  have b := K_pos
  constructor
  · rw [bottom,edge,div_lt_iff₀ (by positivity)]
    linarith only [mul_pos b (sq_pos_of_pos (sub_pos.mpr gap))]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos b) offset_pos

theorem two_levels {d : ℝ} (i : d∈Ioo bottom edge) :
    ∃ x y, x∈Ioo (0:ℝ) 1 ∧ y∈Ioo (0:ℝ) 1 ∧ x≠y ∧
      angle x=d ∧ angle y=d ∧ 0<deriv angle x ∧ deriv angle y<0 := by
  have a := slope_pos
  have b := K_pos
  have j := i.1
  rw [bottom,div_lt_iff₀ (by positivity)] at j
  have e : -(offset+slope)^2<4*slope*(d/K) := by
    rw [←mul_div_assoc,lt_div_iff₀ b]
    linarith only [j]
  have v : d/K < -offset := by
    rw [div_lt_iff₀ b]
    simpa only [edge,neg_mul,mul_comm K] using i.2
  obtain ⟨x,y,l,m,n,f,g,t,w⟩ := two_ratios a gap e v
  refine ⟨x,y,l,m,n,?_,?_,?_,?_⟩
  · rw [angle,Q,mul_assoc,f,mul_div_cancel₀ _ b.ne']
  · rw [angle,Q,mul_assoc,g,mul_div_cancel₀ _ b.ne']
  · rw [(angle_d l.1).deriv]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg b (rate_negative l)) t
  rw [(angle_d m.1).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b (rate_negative m)) w

theorem same_level {x y : ℝ} (l : x∈Ioo (0:ℝ) 1) (m : y∈Ioo (0:ℝ) 1)
    (e : angle x=angle y) (n : x≠y) :
    slope*(ellipseVariable x+ellipseVariable y+1)=offset := by
  have u : ellipseVariable x≠ellipseVariable y := fun i => n (ellipse_injective l m i)
  rw [angle,angle,Q,Q] at e
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show K*(ellipseVariable x-ellipseVariable y)*
    (slope*(ellipseVariable x+ellipseVariable y+1)-offset)=0 by linear_combination e)).resolve_left
  exact mul_ne_zero K_pos.ne' (sub_ne_zero.mpr u)

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.window
#print axioms ClosedSimilarity.Limits.Selected.two_levels
#print axioms ClosedSimilarity.Limits.Selected.same_level
