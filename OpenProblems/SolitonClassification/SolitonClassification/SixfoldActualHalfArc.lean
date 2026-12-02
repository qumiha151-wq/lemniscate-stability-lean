import SolitonClassification.SixfoldArcAngles
import SolitonClassification.SixfoldHalfArcEstimate
import SolitonClassification.SixfoldBroadTrajectory
import SolitonClassification.SixfoldTimeColumn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
noncomputable section
open Set Metric SolitonClassification.Rotating
open SolitonClassification.Reflected (boxFn mesh Flow)
set_option backward.isDefEq.respectTransparency false

theorem sixfold_seam_radii {u : Triple} (hu : u∈box) :
    0<u 0 ∧ rotatingP (seed u) (u 2)<0 := by
  have hr : ‖u-center‖≤radius := by simpa [box,Metric.mem_closedBall,dist_eq_norm] using hu
  have h := (norm_le_pi_norm (u-center) 0).trans hr
  change |u 0-center 0|≤radius at h
  norm_num [center,radius,abs_le] at h
  have z : rotatingP (seed u) (u 2)≤ -0.690 := (endpoint_coordinates broad_trajectory hu).2.2.2
  exact ⟨by linarith,by linarith⟩

private theorem time_bound {u : Triple} (hu : u∈box) : u 2≤mark 336 := by
  have hr : ‖u-center‖≤radius := by simpa [box,Metric.mem_closedBall,dist_eq_norm] using hu
  have b := (norm_le_pi_norm (u-center) 2).trans hr
  change |u 2-center 2|≤radius at b
  rw [show center 2=2.5176639590121384 by rfl] at b
  norm_num [mark,broadStep,radius,abs_le] at b ⊢
  linarith

private theorem broad_tangent {u : Triple} (hu : u∈box) {s : ℝ} (hs : s∈Icc 0 (mark 336)) :
    HasDerivAt (rotatingX (seed u)) (Real.cos (rotatingAngle (seed u) s)) s ∧
    HasDerivAt (rotatingY (seed u)) (Real.sin (rotatingAngle (seed u) s)) s := by
  let a := seed u
  have endtime : mark 336=center 2+radius := by
    rw [show center 2=2.5176639590121384 by rfl];norm_num [mark,broadStep,radius]
  rw [endtime] at hs
  have ht : rotatingTrajectory a s∈outerTube := by
    change Flow s (seed u)∈outerTube
    apply outerTube_of_margin (broad_trajectory.margin _ (expanded_start hu) _ hs);simp
  have der := rotatingTrajectory_derivative a s
  rw [clippedField_eq ht] at der
  have d := hasDerivAt_pi.mp der
  have dp : HasDerivAt (rotatingP a) (-rotatingK a s*rotatingQ a s) s := d 2
  have dq : HasDerivAt (rotatingQ a) (1+rotatingK a s*rotatingP a s) s := d 3
  have da : HasDerivAt (rotatingAngle a) (rotatingK a s) s := d 5
  exact ⟨profileX_hasDerivAt _ _ _ _ s dp dq da,profileY_hasDerivAt _ _ _ _ s dp dq da⟩

private theorem whole_angle {u : Triple} (hu : u∈box) {s : ℝ} (hs : s∈Icc 0 (mark 336)) :
    rotatingAngle (seed u) s∈Icc (-7/100:ℝ) (208/100:ℝ) := by
  have z : mark 0=0 := by simp [mark]
  by_cases a : s≤mark 40
  · have b := angles0 hu ⟨z.symm▸hs.1,a⟩; exact ⟨b.1,b.2.trans (by norm_num)⟩
  by_cases b : s≤mark 96
  · have r := angles40 hu ⟨le_of_not_ge a,b⟩;exact ⟨r.1,r.2.trans (by norm_num)⟩
  by_cases c : s≤mark 112
  · exact angles96 hu ⟨le_of_not_ge b,c⟩
  by_cases d : s≤mark 256
  · have r := angles112 hu ⟨le_of_not_ge c,d⟩;exact ⟨le_trans (by norm_num) r.1,r.2⟩
  by_cases e : s≤mark 264
  · exact angles256 hu ⟨le_of_not_ge d,e⟩
  by_cases f : s≤mark 272
  · exact angles264 hu ⟨le_of_not_ge e,f⟩
  have r := angles272 hu ⟨le_of_not_ge f,hs.2⟩;exact ⟨r.1,r.2.trans (by norm_num)⟩

private theorem interior_height {u : Triple} (hu : u∈box) : 0.08≤rotatingX (seed u) (mark 264) := by
  let a := seed u
  let s := mark 264
  let z := rotatingAngle a s
  have row := node264 (seed u) (expanded_start hu)
  have p := row 2;have q := row 3;have ang := row 5
  change (boxFn SixfoldBroadB228.b264 2).Contains mesh (rotatingP a s) at p
  change (boxFn SixfoldBroadB228.b264 3).Contains mesh (rotatingQ a s) at q
  change (boxFn SixfoldBroadB228.b264 5).Contains mesh z at ang
  norm_num [boxFn,SixfoldBroadB228.b264,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at p q ang
  have angle : |z-Real.pi/2|≤0.01 := abs_le.mpr
    ⟨by linarith [Real.pi_lt_d6],by linarith [Real.pi_gt_d6]⟩
  have sn := (Real.abs_sin_sub_sin_le z (Real.pi/2)).trans angle
  have cs := (Real.abs_cos_sub_cos_le z (Real.pi/2)).trans angle
  rw [Real.sin_pi_div_two] at sn
  rw [Real.cos_pi_div_two,sub_zero] at cs
  have pos : 0.1*0.99≤(-rotatingP a s)*Real.sin z := by
    apply mul_le_mul (by linarith) (by linarith [(abs_le.mp sn).1]) (by norm_num) (by linarith)
  have error : |rotatingQ a s *Real.cos z|≤1.1*0.01 := by
    rw [abs_mul];apply mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩) cs (abs_nonneg _) (by norm_num)
  change 0.08≤rotatingQ a s*Real.cos z-rotatingP a s*Real.sin z
  linarith [(abs_le.mp error).1]

private theorem height_positive {u : Triple} (hu : u∈box) {s : ℝ} (hs : s∈Ioc 0 (mark 336)) :
    0<rotatingX (seed u) s := by
  let a := seed u
  have cospos {t : ℝ} (h : rotatingAngle a t∈Icc (-7/100:ℝ) (156/100:ℝ)) :
      0≤Real.cos (rotatingAngle a t) := by
    apply Real.cos_nonneg_of_mem_Icc;constructor <;> linarith [h.1,h.2,Real.pi_gt_d6]
  apply positive_height (h:=(broadStep:ℝ)) mark_pos (by norm_num [broadStep])
    (fun t ht => (broad_tangent hu ht).1) (fun t => Real.abs_cos_le_one _)
    (by simp [rotatingX,profileX,rotatingP,rotatingQ,rotatingAngle,rotatingTrajectory_zero,seed,start])
    (interior_height hu) ?_ ?_ ?_ ?_ s hs
  · intro t ht
    have e := angles0 hu (x:=t) ⟨by simpa [mark] using ht.1,ht.2⟩
    have v : |rotatingAngle a t|≤Real.pi/3 := abs_le.mpr
      ⟨by linarith [e.1,Real.pi_gt_d6],by linarith [e.2,Real.pi_gt_d6]⟩
    have lb := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (rotatingAngle a t)) (by linarith [Real.pi_pos] : Real.pi/3≤Real.pi) v
    simpa only [Real.cos_pi_div_three,Real.cos_abs] using lb
  · intro t ht;exact cospos (angles40 hu ht)
  · intro t ht
    have e := angles112 hu ht
    apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> linarith [e.1,e.2,Real.pi_gt_d6,Real.pi_lt_d6]
  · intro t ht;exact cospos (angles272 hu ht)

theorem sixfold_half_injective {u : Triple} (hu : u∈box) :
    Set.InjOn (fun s => (-rotatingY (seed u) s,rotatingX (seed u) s)) (Icc 0 (u 2)) := by
  let a := seed u
  have slope {s : ℝ} (hs : s∈Icc 0 (u 2)) :
      HasDerivAt (fun t => rotatingX a t+rotatingY a t) (Real.cos (rotatingAngle a s)+Real.sin (rotatingAngle a s)) s :=
    (broad_tangent hu ⟨hs.1,hs.2.trans (time_bound hu)⟩).1.add (broad_tangent hu ⟨hs.1,hs.2.trans (time_bound hu)⟩).2
  have mono : StrictMonoOn (fun t => rotatingX a t+rotatingY a t) (Icc 0 (u 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun s hs => (slope hs).continuousAt.continuousWithinAt)
    intro s hs;have e := interior_subset hs;rw [(slope e).deriv]
    have θ := whole_angle hu ⟨e.1,e.2.trans (time_bound hu)⟩
    have pos : 0<Real.sin (rotatingAngle a s+Real.pi/4) := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [θ.1,Real.pi_gt_d6]) (by linarith [θ.2,Real.pi_gt_d6])
    rw [Real.sin_add,Real.cos_pi_div_four,Real.sin_pi_div_four,←add_mul] at pos
    linarith [pos_of_mul_pos_left pos (by positivity)]
  intro s hs t ht e
  apply mono.injOn hs ht
  have ex := congrArg Prod.snd e
  have ey := congrArg Prod.fst e
  change rotatingX a s=rotatingX a t at ex
  change -rotatingY a s= -rotatingY a t at ey
  linarith

theorem sixfold_half_wedge {u : Triple} (hu : u∈box) (hz : residual (Real.pi/6) u=0) :
    ∀s∈Ioo 0 (u 2),0<rotatingX (seed u) s ∧
      0<Real.sin (Real.pi/6)*(-rotatingY (seed u) s)-Real.cos (Real.pi/6)*rotatingX (seed u) s := by
  let a := seed u
  let δ := Real.pi/6
  let D := fun t => Real.sin δ*(-rotatingY a t)-Real.cos δ*rotatingX a t
  have der {s : ℝ} (hs : s∈Icc 0 (u 2)) : HasDerivAt D (-Real.cos (rotatingAngle a s-δ)) s := by
    have t := broad_tangent hu ⟨hs.1,hs.2.trans (time_bound hu)⟩
    convert! (t.2.neg.const_mul (Real.sin δ)).sub (t.1.const_mul (Real.cos δ)) using 1
    rw [Real.cos_sub];ring
  have anti : StrictAntiOn D (Icc 0 (u 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (fun s hs => (der hs).continuousAt.continuousWithinAt)
    intro s hs;have e := interior_subset hs;rw [(der e).deriv]
    have θ := whole_angle hu ⟨e.1,e.2.trans (time_bound hu)⟩
    apply neg_neg_of_pos;apply Real.cos_pos_of_mem_Ioo;dsimp only [δ]
    constructor <;> linarith [θ.1,θ.2,Real.pi_gt_d6]
  have q : rotatingQ a (u 2)=0 := congrFun hz 1
  have angle : rotatingAngle a (u 2)-δ=0 := congrFun hz 2
  have seam : D (u 2)=0 := by
    simp only [D,rotatingX,rotatingY,profileX,profileY,q,sub_eq_zero.mp angle,zero_mul,zero_add,zero_sub];ring
  intro s hs
  have strict := anti ⟨hs.1.le,hs.2.le⟩ ⟨(time_positive hu).le,le_rfl⟩ hs.2
  exact ⟨height_positive hu ⟨hs.1,hs.2.le.trans (time_bound hu)⟩,seam ▸ strict⟩

#print axioms sixfold_half_injective
#print axioms sixfold_half_wedge
end
end ClosedSimilarity.AxisReturn.Sixfold.Tape
