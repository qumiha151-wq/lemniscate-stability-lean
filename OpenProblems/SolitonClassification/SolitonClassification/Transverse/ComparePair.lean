import SolitonClassification.Transverse.SingularTravel

/-! # Endpoint control of the corrected invariants on arbitrary subarcs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)
variable {t : ℝ}

def foot (t : ℝ) := floorSlope c*(p.layer+t)

include p in
theorem slope_pos : 0 < floorSlope c := slope_positive p.z.passage.width.pos

theorem foot_pos (j : 0 ≤ t) : 0 < p.foot t :=
  mul_pos p.slope_pos (add_pos_of_pos_of_nonneg p.layer_pos j)

theorem foot_mono : Monotone p.foot :=
  fun _ _ v => mul_le_mul_of_nonneg_left (add_le_add_right v _) p.slope_pos.le

theorem root_le (k : p.Floor) (i : t ∈ Icc 0 rightTime) :
    √(p.foot t) ≤ p.flow.r t := (Real.sqrt_le_iff.mpr ⟨(p.flow.r_pos (p.live i)).le,k _ i⟩)

variable {C s : ℝ}

theorem tensor_move (a : UniformCost C) (k : p.Floor)
    (l : 0 ≤ s) (m : s ≤ t) (n : t ≤ rightTime) :
    ‖p.tensorC t-p.tensorC s‖ ≤ 2*C/(floorSlope c*√(p.foot s)) := by
  have g := zero_lt_one.trans_le a.large
  have d := p.slope_pos
  let b (x : ℝ) := 2*C/(floorSlope c*√(p.foot x))
  have e : 0 ≤ b t := by unfold b; positivity
  refine le_trans ?_ (sub_le_self (b s) e)
  apply potential_bound m
  intro x v
  have j : x ∈ Icc 0 rightTime := ⟨l.trans v.1,v.2.trans n⟩
  refine ⟨_,_,p.tensorC_d j,inverse_root_d d
    (add_pos_of_pos_of_nonneg p.layer_pos j.1),?_⟩
  rw [neg_neg,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (p.flow.r_pos (p.live j))]
  have z := p.foot_pos j.1
  exact div_le_div₀ g.le (a.dtensor p j) (by change 0 < (√(p.foot x))^3;positivity)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (p.root_le k j) _)

theorem cross_move (a : UniformCost C) (k : p.Floor)
    (l : 0 ≤ s) (m : s ≤ t) (n : t ≤ rightTime) :
    |p.crossC t-p.crossC s| ≤ C/(floorSlope c*p.foot s) := by
  have g := zero_lt_one.trans_le a.large
  have d := p.slope_pos
  let b (x : ℝ) := C/(floorSlope c*p.foot x)
  have u := p.foot_pos (l.trans m)
  have e : 0 ≤ b t := by unfold b; positivity
  rw [← Real.norm_eq_abs]
  refine le_trans ?_ (sub_le_self (b s) e)
  apply potential_bound m
  intro x v
  have j : x ∈ Icc 0 rightTime := ⟨l.trans v.1,v.2.trans n⟩
  refine ⟨_,_,p.crossC_d j,inverse_line_d d
    (add_pos_of_pos_of_nonneg p.layer_pos j.1),?_⟩
  rw [neg_neg,Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0 ≤ p.flow.r x^4)]
  have z := p.foot_pos j.1
  exact div_le_div₀ g.le (a.dcross p j) (pow_pos z _)
    ((pow_le_pow_left₀ z.le (k x j) 2).trans_eq (by ring))

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.tensor_move
#print axioms ClosedSimilarity.Limits.Ray.Trip.cross_move
