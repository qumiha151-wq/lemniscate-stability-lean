import SolitonClassification.SixfoldActualCurvature
import SolitonClassification.SixfoldBroadTrajectory

namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
noncomputable section
open Set Metric SolitonClassification.Rotating
open SolitonClassification.Reflected (Flow)
set_option backward.isDefEq.respectTransparency false

theorem sixfold_half_inflection {u : Triple} (hu : u∈box) :
    ∃t∈Ioo 0 (u 2),rotatingK (seed u) t=0 ∧ deriv (rotatingK (seed u)) t<0 ∧
      ∀s∈Icc 0 (u 2),rotatingK (seed u) s=0 → s=t := by
  let a := seed u
  let K := rotatingK a
  have zero : mark 0=0 := by simp [mark]
  have bounds : mark 200<u 2 ∧ u 2≤mark 336 := by
    have hr : ‖u-center‖≤radius := by simpa [box,Metric.mem_closedBall,dist_eq_norm] using hu
    have b := (norm_le_pi_norm (u-center) 2).trans hr
    change |u 2-center 2|≤radius at b
    rw [show center 2=2.5176639590121384 by rfl] at b
    norm_num [mark,broadStep,radius,abs_le] at b ⊢
    exact ⟨by linarith,by linarith⟩
  have pre {s : ℝ} (hs : s∈Icc (mark 0) (mark 168)) : 0<K s := by
    have x := (curvRange0 hu hs).1;change (10/100:ℝ)≤K s at x;linarith
  have post {s : ℝ} (hs : s∈Icc (mark 200) (mark 336)) : K s<0 := by
    have x := (curvRange200 hu hs).2;change K s≤ -10/100 at x;linarith
  have mid {s : ℝ} (hs : s∈Icc (mark 168) (mark 200)) : HasDerivAt K (rotatingV a s) s ∧ rotatingV a s<0 := by
    have ts : s∈Icc 0 (u 2) := ⟨by linarith [show mark 0≤mark 168 from mark_mono (by norm_num),hs.1],hs.2.trans bounds.1.le⟩
    have tube : rotatingTrajectory a s∈outerTube := by
      apply outerTube_of_margin ((actual_tube_of_chain broad_trajectory) _ hu _ ts)
      change ‖rotatingTrajectory a s-rotatingTrajectory a s‖≤1/100;simp
    have d := rotatingTrajectory_derivative a s
    rw [clippedField_eq tube] at d
    have r := (curvRange168 hu hs).2
    exact ⟨hasDerivAt_pi.mp d 0,by change 8*rotatingTrajectory a s 1<0;change rotatingTrajectory a s 1≤ -10/100 at r;linarith⟩
  have cont : ContinuousOn K (Icc (mark 168) (mark 200)) := fun s hs => (mid hs).1.continuousAt.continuousWithinAt
  have mono : StrictAntiOn K (Icc (mark 168) (mark 200)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont
    intro s hs;rw [(mid (interior_subset hs)).1.deriv];exact (mid (interior_subset hs)).2
  have sign0 := pre (s:=mark 168) ⟨mark_mono (by norm_num),le_rfl⟩
  have sign1 := post (s:=mark 200) ⟨le_rfl,mark_mono (by norm_num)⟩
  obtain ⟨t,ht,zt⟩ := intermediate_value_Icc' (mark_mono (by norm_num : 168≤200)) cont
    (show (0:ℝ)∈Icc (K (mark 200)) (K (mark 168)) from ⟨sign1.le,sign0.le⟩)
  have positive : 0<mark 168 := by norm_num [mark,broadStep]
  refine ⟨t,⟨positive.trans_le ht.1,ht.2.trans_lt bounds.1⟩,zt,(mid ht).1.deriv ▸ (mid ht).2,?_⟩
  intro s hs zs
  change K s=0 at zs
  by_cases early : s≤mark 168
  · have q := pre ⟨by simpa only [zero] using hs.1,early⟩;linarith
  by_cases late : mark 200≤s
  · have q := post ⟨late,hs.2.trans bounds.2⟩;linarith
  exact mono.injOn ⟨le_of_not_ge early,le_of_not_ge late⟩ ht (zs.trans zt.symm)

#print axioms sixfold_half_inflection
end
end ClosedSimilarity.AxisReturn.Sixfold.Tape
