import LengthGrowth.ActualFlow.RealPlaneProjection
import LengthGrowth.ActualFlow.RealPlaneWave

/-! The two real projections in the coordinates of the original tail theorem. -/
noncomputable section
open Real Set MeasureTheory
namespace LengthGrowth.RotatingFront.RealPlanes

open Tail

variable {o a : ℝ}

def coords (o h : ℝ) (x : V4) : V2 :=
  ![projK o h (x 0) (x 1) (x 2) (x 3),projP o h (x 0) (x 1) (x 2) (x 3)]

namespace Root


theorem left_v (o a : ℝ) : v o (-a) = w a - u o a := by
  simp [v,w,u,div_neg,sub_eq_add_neg]

def model (H : Root o a) : Block where
  w := o
  a := a
  v := RealPlanes.v o (-a)
  r := RealPlanes.v o a
  sw := abs_le.mpr ⟨by linarith only [H.omega.1],by linarith only [H.omega.2]⟩
  sa := abs_le.mpr ⟨by linarith only [H.range.1],by linarith only [H.range.2]⟩
  lo := by linarith only [(H.parameters (Or.inr rfl)).2.1]
  hi := (H.parameters (Or.inr rfl)).2.2.1
  lo' := by linarith only [(H.parameters (Or.inl rfl)).2.1]
  hi' := (H.parameters (Or.inl rfl)).2.2.1
  hs := by rw [left_v o a,v,w]; ring
  hp := by rw [left_v o a,mul_comm]; exact H.product (Or.inl rfl)
  hw := by rw [left_v o a,v]; linarith only [H.frequency (Or.inl rfl)]

variable (H : Root o a)
include H

theorem speed : 1/4 ≤ H.model.a := by
  change 1/4 ≤ a
  linarith only [H.range.1]

theorem small_coords {h : ℝ} (hh : h = a ∨ h = -a) (x : V4) :
    |coords o h x 0| ≤ 8/5*‖x‖ ∧ |coords o h x 1| ≤ 8/5*‖x‖ := by
  rw [show (8/5:ℝ) = 1.6 by norm_num]
  exact H.project_bound hh (coord4 x 0) (coord4 x 1) (coord4 x 2) (coord4 x 3)

theorem split (x : V4) :
    H.model.incl (coords o (-a) x) + H.model.opposite.incl (coords o a x) = x := by
  obtain ⟨hk,hp,hf,hg⟩ := H.decompose (x 0) (x 1) (x 2) (x 3)
  apply eq4 hk hp
  · change (3/2-v o (-a))*(coords o (-a) x 0)-2*a*(coords o (-a) x 1) +
      ((3/2-v o a)*(coords o a x 0)-2*(-a)*(coords o a x 1)) = x 2
    change planeF o (-a) (coords o (-a) x 0) (coords o (-a) x 1) +
      planeF o a (coords o a x 0) (coords o a x 1) = x 2 at hf
    unfold planeF at hf
    linarith only [hf]
  · change (o+2*a*v o (-a))*(coords o (-a) x 0)+(3/2-v o (-a)+4*a^2)*(coords o (-a) x 1) +
      ((o+2*(-a)*v o a)*(coords o a x 0)+(3/2-v o a+4*(-a)^2)*(coords o a x 1)) = x 3
    change planeG o (-a) (coords o (-a) x 0) (coords o (-a) x 1) +
      planeG o a (coords o a x 0) (coords o a x 1) = x 3 at hg
    unfold planeG at hg
    linarith only [hg]

theorem stable_coords (x : V4) : H.model.sProj x = coords o (-a) x := by
  have hi := congrArg H.model.sProj (H.split x)
  rw [map_add,Block.s_stable,H.model.s_unstable H.speed,add_zero] at hi
  exact hi.symm

theorem unstable_coords (x : V4) : H.model.uProj x = coords o a x := by
  have hi := congrArg H.model.uProj (H.split x)
  rw [map_add,Block.u_stable,H.model.u_unstable H.speed,zero_add] at hi
  exact hi.symm

end Root

end LengthGrowth.RotatingFront.RealPlanes
