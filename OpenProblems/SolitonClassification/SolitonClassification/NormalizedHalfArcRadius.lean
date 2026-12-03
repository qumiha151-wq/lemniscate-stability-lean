import SolitonClassification.SixfoldSeamMotion
import SolitonClassification.SixfoldSectorGluing
import SolitonClassification.Rotating.FlowJoint

noncomputable section
open Set Complex SolitonClassification.Rotating ClosedSimilarity.SixfoldSector
namespace ClosedSimilarity.AxisReturn

private def supportPair (a : State) : ℂ := ⟨-a 2,a 3⟩

private theorem support_pair_radius (u : Triple) (s : ℝ) :
    ‖Sixfold.Geometry.plotted u s‖=‖supportPair (rotatingTrajectory (seed u) s)‖ := by
  change ‖supportPair (rotatingTrajectory (seed u) s)*phase (rotatingAngle (seed u) s)‖=_
  rw [norm_mul]
  simp [phase,Complex.norm_exp]

private theorem support_pair_dist (a b : State) :
    |‖supportPair a‖-‖supportPair b‖|≤2*dist a b := by
  apply (abs_norm_sub_norm_le _ _).trans
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have d₂ := norm_le_pi_norm (a-b) 2
  have d₃ := norm_le_pi_norm (a-b) 3
  change |a 2-b 2| ≤ ‖a-b‖ at d₂
  change |a 3-b 3| ≤ ‖a-b‖ at d₃
  change |-(a 2)- -(b 2)|+|a 3-b 3| ≤ _
  rw [show -(a 2)- -(b 2)= -(a 2-b 2) by ring,abs_neg,dist_eq_norm]
  linarith

private theorem seed_dist (u v : Triple) : dist (seed u) (seed v)≤dist u v := by
  simp only [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h₀:=norm_le_pi_norm (u-v) 0
  have h₁:=norm_le_pi_norm (u-v) 1
  fin_cases i
  · exact h₁
  · simp [seed,start]
  · change |-(u 0)- -(v 0)|≤‖u-v‖
    rw [show -(u 0)- -(v 0)= -(u 0-v 0) by ring,abs_neg]
    exact h₀
  all_goals simp [seed,start]

/-- All corresponding radii on the normalized physical first arcs vary uniformly
with the two shooting seeds, including the variable arclength durations. -/
theorem normalized_half_arc_radii {u v : Triple} {T x : ℝ}
    (hu : u 2∈Icc 0 T) (hv : v 2∈Icc 0 T) (hx : x∈Icc (0:ℝ) 1) :
    |‖Sixfold.Geometry.plotted u (u 2*x)‖-‖Sixfold.Geometry.plotted v (v 2*x)‖| ≤
      2*(Real.exp (17*T)+75)*dist u v := by
  have times (z : Triple) (hz : z 2∈Icc 0 T) : z 2*x∈Icc 0 T :=
    ⟨mul_nonneg hz.1 hx.1,(mul_le_of_le_one_right hz.1 hx.2).trans hz.2⟩
  have td : dist (u 2*x) (v 2*x)≤dist u v := by
    rw [Real.dist_eq,←sub_mul,abs_mul,abs_of_nonneg hx.1,dist_eq_norm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans (norm_le_pi_norm (u-v) 2)
  have pd : dist (u 2*x,seed u) (v 2*x,seed v)≤dist u v := max_le td (seed_dist u v)
  have joint := (supportFlow_joint_lipschitz 1 (by norm_num) T).dist_le_mul
    (x:=(u 2*x,seed u)) ⟨times u hu,mem_univ _⟩ (y:=(v 2*x,seed v)) ⟨times v hv,mem_univ _⟩
  change dist (rotatingTrajectory (seed u) (u 2*x)) (rotatingTrajectory (seed v) (v 2*x))≤
    (Real.exp (17*T)+75)*dist (u 2*x,seed u) (v 2*x,seed v) at joint
  rw [support_pair_radius,support_pair_radius]
  apply (support_pair_dist _ _).trans
  have bound:=joint.trans (mul_le_mul_of_nonneg_left pd (by positivity))
  linarith

end ClosedSimilarity.AxisReturn
#print axioms ClosedSimilarity.AxisReturn.normalized_half_arc_radii
