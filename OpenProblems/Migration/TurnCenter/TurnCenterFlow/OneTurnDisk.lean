import TurnCenterFlow.CircleSupport

/-! # The common signed-center disk starting at a one-turn sublevel -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace MigrationGeometry.Flow.TurnCenter
namespace Actual

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n t s a b x y u v h k r : ℝ}

namespace Motion

/-- No additional first-mode, fourth-moment, support or drift assumptions. -/
theorem one_turn_disk (hf : c.IsNormalFEF) (n1 : |n|=1)
    (turn : arcTurn (c.position 0) 0 c.period=2*π*n)
    (start : 2*c.normalizedProduct 0 ≤ 4*π^2+12)
    (hs : 0≤s) (st : s≤t) :
    Metric.closedBall (center c n s) (13/25*radius c n s+radius c n t/100)
      ⊆ convexHull ℝ (range (c.position t)) := by
  have nz : n≠0 := abs_ne_zero.mp (by rw [n1];norm_num)
  have sq : n^2=1 := by rw [←sq_abs,n1,one_pow]
  let w : Run := ⟨c,hf,n,nz,turn⟩
  have cap : deficit c n 0≤12 := by
    unfold deficit
    rw [mul_pow (2*π),sq]
    linarith only [start]
  have a : deficit c n 0 ≤ NashConstants.allowance n := by
    unfold NashConstants.allowance
    linarith only [cap,pi_gt_three,sqrt_nonneg (1+16*n^2)]
  have small : deviation c n 0 ≤ 14/25 := by
    have h : deficit c n 0=4*π^2*(n^2*deviation c n 0^2) := by
      have i : deviation c n 0=(w.cut le_rfl).t := w.dev_eq le_rfl
      rw [i];exact w.diff_eq le_rfl
    rw [h,sq,one_mul] at cap
    exact normalized_cap cap
  have low (z : ℝ) (h : 0≤z) : (w.cut h).t≤14/25 := (w.control sq.ge a h).trans small
  have m (z : ℝ) (h : 0≤z) : (w.cut h).SpeedBound (13/25) :=
    (w.cut h).one_speed n1 (low z h) ((w.cut h).angles n1 (low z h)).2
  have ht := hs.trans st
  have pos := (w.cut ht).radius_pos
  rw [w.rad] at pos
  exact turn_center_disk pos (w.drift m hs st)
    (w.support ht ((w.cut ht).one_support n1 (low t ht)))

end Motion

end

/-! ## Applying the disk theorem from a later sublevel time -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n t s a b x y u v h k r : ℝ}

namespace Motion

theorem one_turn_from (hf : c.IsNormalFEF) (n1 : |n|=1)
    (turn : arcTurn (c.position 0) 0 c.period=2*π*n)
    (ha : 0≤a) (start : 2*c.normalizedProduct a ≤ 4*π^2+12)
    (u : a≤s) (st : s≤t) :
    Metric.closedBall (center c n s) (13/25*radius c n s+radius c n t/100)
      ⊆ convexHull ℝ (range (c.position t)) := by
  let w := c.rescaled 1 a one_pos ha
  have init : 2*w.normalizedProduct 0 ≤ 4*π^2+12 := by
    rw [show w.normalizedProduct 0=c.normalizedProduct a from c.offset_product ha];exact start
  have h := one_turn_disk (c.rescaled_isNormalFEF hf 1 a one_pos ha) n1
    ((c.offset_turn hf ha).trans turn) init (sub_nonneg.mpr u) (show s-a≤t-a by linarith only [st])
  have pos (z : ℝ) : w.position (z-a) = c.position z := by
    funext y
    simp only [w,rescaled_position,one_pow,div_one,one_smul,show ∀ x : ℝ, a+(x-a)=x from fun x => by ring]
  have rad (z : ℝ) : radius w n (z-a)=radius c n z := by
    simp only [w,radius,rescaled_energy,one_pow,div_one,show ∀ x : ℝ, a+(x-a)=x from fun x => by ring]
  have ctr (z : ℝ) : center w n (z-a)=center c n z := by
    rw [center,pos];rfl
  change Metric.closedBall (center w n (s-a)) (13/25*radius w n (s-a)+radius w n (t-a)/100)
      ⊆ convexHull ℝ (range (w.position (t-a))) at h
  rwa [ctr,rad,rad,pos] at h

end Motion

end

end Actual

end MigrationGeometry.Flow.TurnCenter

#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.one_turn_disk
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.one_turn_from
