import SolitonClassification.Transverse.DefectEstimate

/-! # A single stress lower bound from the microscopic turn through macroscopic return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def floorSlope (c : ℝ) := c/(24*(1+rightTime))

theorem slope_positive {c : ℝ} (h : 0 < c) : 0 < floorSlope c := by
  have t := right_pos
  unfold floorSlope
  positivity

theorem height_floor {t : ℝ} (i : t ∈ Icc 0 rightTime) : t/6 ≤ waveHeight t := by
  have d := (le_div_iff₀ (mul_pos two_pos γ_pos)).mp i.2
  unfold waveHeight
  linarith only [mul_le_mul_of_nonneg_left d i.1]

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)
variable {t : ℝ}

def layer := 1/p.z.R^4
theorem layer_pos : 0 < p.layer := by have := p.z.pos;unfold layer;positivity
theorem layer_le : p.layer ≤ 1 :=
  div_le_self zero_le_one (one_le_pow₀ p.z.passage.one)

def Floor := ∀ t ∈ Icc 0 rightTime, floorSlope c*(p.layer+t) ≤ p.flow.r t^2

theorem has_floor (k : ∀ t ∈ Icc 0 rightTime, |waveHeight t-p.flow.w t| < c/48) :
    p.Floor := by
  intro t i
  have d := p.z.passage.width.pos
  have u := right_pos
  rw [p.flow.r_sq]
  rcases le_total t (c/4) with j|j
  · have e := p.z.passage.linear (show t ∈ Icc 0 (c/4) from ⟨i.1,j⟩)
    rw [← p.z.motionW,show 3*threshold q/p.z.R^4 = 3*threshold q*p.layer by unfold layer;ring] at e
    have a : floorSlope c ≤ c := by
      unfold floorSlope
      exact div_le_self d.le (by linarith only [u])
    refine (mul_le_mul_of_nonneg_right a (add_nonneg p.layer_pos.le i.1)).trans ?_
    change _ ≤ 2*‖p.z.motion.W t‖
    linarith only [e,mul_le_mul_of_nonneg_right p.z.passage.width.bound p.layer_pos.le,
      mul_pos d p.layer_pos]
  · have a := mul_le_mul_of_nonneg_left (add_le_add p.layer_le i.2) (slope_positive d).le
    rw [show floorSlope c*(1+rightTime)=c/24 by unfold floorSlope;field_simp] at a
    linarith only [a,(abs_lt.mp (k t i)).2,height_floor i,j]

end Trip

namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem floors : ∀ᶠ n in atTop, (f.p n).Floor := by
  have d := (f.p 0).z.passage.width.pos
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp f.return_norm _ (by positivity : 0 < c/48)]
    with n h
  apply (f.p n).has_floor
  intro t i
  exact Real.dist_eq .. ▸ h t ⟨i.1,i.2.trans right_end.le⟩

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.floors
