import SolitonClassification.SixfoldShootingBox
import SolitonClassification.Rotating.FlowTube

/-! Direct kernel bounds on the sixfold shooting box through arclength 1/16. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold
open Set Metric SolitonClassification.Rotating
set_option backward.isDefEq.respectTransparency false

private theorem initial_coordinates {u : Triple} (hu : u∈box) :
    2.7<u 0 ∧ u 0<2.8 ∧ 2.39<u 1 ∧ u 1<2.41 := by
  have h : ‖u-center‖≤radius := by simpa [box,Metric.mem_closedBall,dist_eq_norm] using hu
  have b (i : Fin 3) : |u i-center i|≤radius := (norm_le_pi_norm (u-center) i).trans h
  have a0 := abs_le.mp (b 0)
  have a1 := abs_le.mp (b 1)
  norm_num [center,radius] at a0 a1
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem initial_tube {u : Triple} (hu : u∈box) {s : ℝ} (hs : s∈Icc 0 (1/16 : ℝ)) :
    outerTubeMargin (rotatingTrajectory (seed u) s) (1/100) ∧
    0<rotatingK (seed u) s ∧ |rotatingAngle (seed u) s| ≤ 17/32 := by
  obtain ⟨d0,d1,k0,k1⟩ := initial_coordinates hu
  have b (i : Fin 6) := supportFlow_coordinate_displacement 1 (by norm_num) (seed u) s i
  have b0 := b 0;have b1 := b 1;have b2 := b 2;have b3 := b 3;have b4 := b 4;have b5 := b 5
  simp only [abs_of_nonneg hs.1] at b0 b1 b2 b3 b4 b5
  change |rotatingTrajectory (seed u) s 0-u 1|≤36*s at b0
  change |rotatingTrajectory (seed u) s 1-0|≤40*s at b1
  change |rotatingTrajectory (seed u) s 2-(-u 0)|≤75*s at b2
  change |rotatingTrajectory (seed u) s 3-0|≤75*s at b3
  change |rotatingTrajectory (seed u) s 4-0|≤0*s at b4
  change |rotatingTrajectory (seed u) s 5-0|≤(17/2)*s at b5
  simp only [sub_zero,zero_mul] at b1 b3 b4 b5
  have c0 := abs_le.mp b0; have c2 := abs_le.mp b2
  refine ⟨⟨?_,by linarith [hs.2],?_,by linarith [hs.2],by linarith⟩,?_,?_⟩
  · have ha : |rotatingTrajectory (seed u) s 0|≤8 := abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.2]⟩
    linarith
  · have ha : |rotatingTrajectory (seed u) s 2|≤8 := abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.2]⟩
    linarith
  · change 0<rotatingTrajectory (seed u) s 0;linarith [hs.2]
  · exact b5.trans (by linarith [hs.2])

private theorem actual_tangent {u : Triple} (hu : u∈box) {s : ℝ} (hs : s∈Icc 0 (1/16 : ℝ)) :
    HasDerivAt (rotatingX (seed u)) (Real.cos (rotatingAngle (seed u) s)) s ∧
    HasDerivAt (rotatingY (seed u)) (Real.sin (rotatingAngle (seed u) s)) s := by
  let a := seed u
  have ht : rotatingTrajectory a s∈outerTube := by
    apply outerTube_of_margin (initial_tube hu hs).1;simp [a]
  have der := rotatingTrajectory_derivative a s
  rw [clippedField_eq ht] at der
  have d := hasDerivAt_pi.mp der
  have dp : HasDerivAt (rotatingP a) (-rotatingK a s*rotatingQ a s) s := d 2
  have dq : HasDerivAt (rotatingQ a) (1+rotatingK a s*rotatingP a s) s := d 3
  have da : HasDerivAt (rotatingAngle a) (rotatingK a s) s := d 5
  exact ⟨profileX_hasDerivAt _ _ _ _ s dp dq da,profileY_hasDerivAt _ _ _ _ s dp dq da⟩

/-- In the plotted frame `(−rotatingY, rotatingX)` the arc leaves the first seam strictly and stays on the interior side of the terminal seam. -/
theorem initial_sector {u : Triple} (hu : u∈box) :
    StrictMonoOn (rotatingX (seed u)) (Icc 0 (1/16 : ℝ)) ∧
    ∀s∈Ioc 0 (1/16 : ℝ),0<rotatingX (seed u) s ∧
      0 < -Real.sin (Real.pi/6)*rotatingY (seed u) s - Real.cos (Real.pi/6)*rotatingX (seed u) s := by
  let a := seed u
  have h0 : rotatingX a 0=0 ∧ rotatingY a 0= -u 0 := by
    simp [a,rotatingX,rotatingY,profileX,profileY,rotatingP,rotatingQ,rotatingAngle,rotatingTrajectory_zero,seed,start]
  have ct (s : ℝ) (hs : s∈Icc 0 (1/16 : ℝ)) : 0<Real.cos (rotatingAngle a s) := by
    have h := (initial_tube hu hs).2.2
    apply Real.cos_pos_of_mem_Ioo;constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,Real.two_le_pi]
  have mono : StrictMonoOn (rotatingX a) (Icc 0 (1/16 : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun s hs => (actual_tangent hu hs).1.continuousAt.continuousWithinAt)
    intro s hs;have h := interior_subset hs;rw [(actual_tangent hu h).1.deriv];exact ct s h
  refine ⟨mono,?_⟩
  intro s hs
  have hi : s∈Icc 0 (1/16 : ℝ) := ⟨hs.1.le,hs.2⟩
  have ho : (0:ℝ)∈Icc 0 (1/16 : ℝ) := by norm_num
  have xpos := mono ho hi hs.1
  rw [h0.1] at xpos
  refine ⟨xpos,?_⟩
  have dx := (convex_Icc (0:ℝ) (1/16:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (actual_tangent hu hs).1.hasDerivWithinAt) (fun s _ => Real.abs_cos_le_one _) ho hi
  have dy := (convex_Icc (0:ℝ) (1/16:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (actual_tangent hu hs).2.hasDerivWithinAt) (fun s _ => Real.abs_sin_le_one _) ho hi
  change |rotatingX a s-rotatingX a 0|≤1*|s-0| at dx
  change |rotatingY a s-rotatingY a 0|≤1*|s-0| at dy
  rw [h0.1,sub_zero,sub_zero,abs_of_pos hs.1,abs_of_pos xpos,one_mul] at dx
  rw [h0.2,sub_zero,abs_of_pos hs.1,one_mul] at dy
  have cs := mul_le_mul_of_nonneg_right (Real.cos_le_one (Real.pi/6)) xpos.le
  rw [Real.sin_pi_div_six]
  change 0 < -(1/2:ℝ)*rotatingY a s-Real.cos (Real.pi/6)*rotatingX a s
  linarith [(abs_le.mp dy).2,(initial_coordinates hu).1,hs.2]

#print axioms initial_tube
#print axioms initial_sector
end ClosedSimilarity.AxisReturn.Sixfold
