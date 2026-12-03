import SolitonClassification.RadialEarlyK
import SolitonClassification.RadialEarlyP
import SolitonClassification.RadialLateK
import SolitonClassification.RadialLateP
import SolitonClassification.NearSixfoldReturns

noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set Metric SolitonClassification.Rotating

private theorem radial_time {u : Triple} (hu : u∈box) : mark 304<u 2 ∧ u 2≤mark 336 := by
  have hr : ‖u-center‖≤radius := by simpa [box,Metric.mem_closedBall,dist_eq_norm] using hu
  have b := (norm_le_pi_norm (u-center) 2).trans hr
  change |u 2-center 2|≤radius at b
  rw [show center 2=2.5176639590121384 by rfl] at b
  norm_num [mark,broadStep,radius,abs_le] at b ⊢
  constructor <;> linarith

private theorem support_derivatives {u : Triple} (hu : u∈box) {s : ℝ} (hs : s∈Icc 0 (u 2)) :
    HasDerivAt (rotatingP (seed u)) (-rotatingK (seed u) s*rotatingQ (seed u) s) s ∧
    HasDerivAt (rotatingQ (seed u)) (1+rotatingK (seed u) s*rotatingP (seed u) s) s := by
  have d:=rotatingTrajectory_derivative (seed u) s
  rw [clippedField_eq (nearby_box_outer u hu s hs)] at d
  exact ⟨hasDerivAt_pi.mp d 2,hasDerivAt_pi.mp d 3⟩

theorem negative_interior_support {u : Triple} (hu : u∈box) {δ : ℝ} (root : residual δ u=0)
    {s : ℝ} (hs : s∈Ioo 0 (u 2)) : rotatingQ (seed u) s<0 := by
  let Q:=rotatingQ (seed u)
  let K:=rotatingK (seed u)
  let P:=rotatingP (seed u)
  have z0 : Q 0=0 := by simp [Q,rotatingQ,seed,start,rotatingTrajectory_zero]
  have ze : Q (u 2)=0 := congrFun root 1
  have tt:=radial_time hu
  have zmark : mark 0=0 := by simp [mark]
  by_cases early : s≤mark 40
  · obtain ⟨t,ht,eq⟩:=exists_hasDerivAt_eq_slope Q (fun x=>1+K x*P x) hs.1
      (fun x hx=>(support_derivatives hu ⟨hx.1,hx.2.trans hs.2.le⟩).2.continuousAt.continuousWithinAt)
      (fun x hx=>(support_derivatives hu ⟨hx.1.le,hx.2.le.trans hs.2.le⟩).2)
    have im : t∈Icc (mark 0) (mark 40) := ⟨by simpa only [zmark] using ht.1.le,ht.2.le.trans early⟩
    have k : 2≤K t := by
      have bound := (radialEarlyK hu im).1
      norm_num at bound
      exact bound
    have p : P t≤ -180/100 := (radialEarlyP hu im).2
    have v : 1+K t*P t<0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k) (by linarith : P t≤0)]
    rw [z0,sub_zero,sub_zero] at eq
    exact neg_of_div_neg_left (eq ▸ v) hs.1.le
  by_cases mid : s≤mark 304
  · have b:= (radialMiddleQ hu ⟨le_of_not_ge early,mid⟩).2
    change rotatingQ (seed u) s≤ -25/100 at b
    linarith
  · obtain ⟨t,ht,eq⟩:=exists_hasDerivAt_eq_slope Q (fun x=>1+K x*P x) hs.2
      (fun x hx=>(support_derivatives hu ⟨hs.1.le.trans hx.1,hx.2⟩).2.continuousAt.continuousWithinAt)
      (fun x hx=>(support_derivatives hu ⟨hs.1.le.trans hx.1.le,hx.2.le⟩).2)
    have im : t∈Icc (mark 304) (mark 336) := ⟨(le_of_not_ge mid).trans ht.1.le,ht.2.le.trans tt.2⟩
    have k : K t≤ -180/100 := (radialLateK hu im).2
    have p : P t≤ -20/100 := (radialLateP hu im).2
    have v : 0<1+K t*P t := by nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : K t≤0) (by linarith : P t≤0)]
    rw [ze] at eq
    have r:= (div_pos_iff_of_pos_right (sub_pos.mpr hs.2)).mp (eq ▸ v)
    change Q s<0
    linarith

def squaredRadius (u : Triple) (s : ℝ) := rotatingP (seed u) s^2+rotatingQ (seed u) s^2

theorem radial_decrease {u : Triple} (hu : u∈box) {δ : ℝ} (root : residual δ u=0) :
    StrictAntiOn (squaredRadius u) (Icc 0 (u 2)) := by
  have d (s : ℝ) (hs : s∈Icc 0 (u 2)) : HasDerivAt (squaredRadius u) (2*rotatingQ (seed u) s) s := by
    have h:=support_derivatives hu hs
    exact ((h.1.pow 2).add (h.2.pow 2)).congr_deriv (by ring)
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (fun s hs=>(d s hs).continuousAt.continuousWithinAt)
  intro s hs
  rw [interior_Icc] at hs
  rw [(d s ⟨hs.1.le,hs.2.le⟩).deriv]
  linarith [negative_interior_support hu root hs]

#print axioms negative_interior_support
#print axioms radial_decrease
end ClosedSimilarity.AxisReturn.Sixfold.Tape
