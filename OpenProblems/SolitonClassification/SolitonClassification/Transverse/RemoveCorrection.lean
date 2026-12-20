import SolitonClassification.Transverse.ComparePair

/-! # Translating the integrated bounds back to the physical pair -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem remove_error {E : Type*} [NormedAddCommGroup E]
    {a b u v : E} {c d : ℝ} (h : ‖a-u-(b-v)‖ ≤ c) (i : ‖u‖ ≤ d) (j : ‖v‖ ≤ d) :
    ‖a-b‖ ≤ c + 2*d := by
  have y := (norm_add_le (a-u-(b-v)) (u-v)).trans
    (add_le_add h ((norm_sub_le _ _).trans (add_le_add i j)))
  rwa [show a-u-(b-v)+(u-v)=a-b by abel,← two_mul] at y

def tensorCost (c C : ℝ) := (2*C/floorSlope c+2*C)/√(floorSlope c)
def crossCost (c C : ℝ) := (C/floorSlope c+2*C)/floorSlope c

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)
variable {t : ℝ}
variable {C s : ℝ}

theorem tensor_span (a : UniformCost C) (k : p.Floor)
    (l : 0 ≤ s) (m : s ≤ t) (n : t ≤ rightTime) :
    p.flow.h*‖p.tensor t - p.tensor s‖ ≤ tensorCost c C / √(p.layer+s) := by
  have z := zero_lt_one.trans_le a.large
  have d := p.slope_pos
  have b := p.foot_pos l
  have y := add_pos_of_pos_of_nonneg p.layer_pos l
  have j (x : ℝ) (v : x ∈ Icc s t) :
      ‖p.tensorPrim x/(p.flow.r x:ℂ)‖ ≤ C/√(p.foot s) := by
    have u : x ∈ Icc 0 rightTime := ⟨l.trans v.1,v.2.trans n⟩
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p.flow.r_pos (p.live u))]
    exact div_le_div₀ z.le (a.tensor p u) (Real.sqrt_pos.mpr b)
      ((Real.sqrt_le_sqrt (p.foot_mono v.1)).trans (p.root_le k u))
  have e := remove_error (p.tensor_move a k l m n)
    (j _ (right_mem_Icc.mpr m)) (j _ (left_mem_Icc.mpr m))
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.flow.hp] at e
  apply e.trans_eq
  rw [foot,tensorCost,Real.sqrt_mul d.le]
  field_simp

theorem cross_span (a : UniformCost C) (k : p.Floor)
    (l : 0 ≤ s) (m : s ≤ t) (n : t ≤ rightTime) :
    p.flow.h*|p.cross t - p.cross s| ≤ crossCost c C / (p.layer+s) := by
  have z := zero_lt_one.trans_le a.large
  have d := p.slope_pos
  have b := p.foot_pos l
  have y := add_pos_of_pos_of_nonneg p.layer_pos l
  have j (x : ℝ) (v : x ∈ Icc s t) :
      ‖(p.crossPrim x).im/p.flow.r x^2‖ ≤ C/p.foot s := by
    have u : x ∈ Icc 0 rightTime := ⟨l.trans v.1,v.2.trans n⟩
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (p.flow.r x))]
    exact div_le_div₀ z.le (a.cross p u) b ((p.foot_mono v.1).trans (k x u))
  have r := p.cross_move a k l m n
  rw [← Real.norm_eq_abs] at r
  have e := remove_error r (j _ (right_mem_Icc.mpr m)) (j _ (left_mem_Icc.mpr m))
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos p.flow.hp] at e
  apply e.trans_eq
  rw [foot,crossCost]
  field_simp

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.tensor_span
#print axioms ClosedSimilarity.Limits.Ray.Trip.cross_span
