import LengthGrowth.TwoEnds.JoinedIntegral

/-! # The intrinsic first derivative and the Neumann traces for every time -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Gauge
namespace System
variable (D : System a n R l m η C B)

open Grid

open Neumann

theorem Evolution.primitive (e : D.Evolution x) (ht : 0 ≤ t) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    D.V x t z - D.V x t 0 = ∫ y in (0:ℝ)..z, (D.frame x).width t * D.P x t y :=
  e.left_integral D ((e.contP D).uncurry_left t) (e.readV D ht) (e.readP D ht)
    (D.right.integrated e.coupled.fixed.1 ht) (D.left.integrated e.coupled.fixed.1 ht) hz

theorem Evolution.slope (e : D.Evolution x) (ht : 0 ≤ t) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (D.V x t) ((D.frame x).width t * D.P x t z) (Icc 0 1) z := by
  have h : Continuous (fun y => (D.frame x).width t * D.P x t y) :=
    continuous_const.mul ((e.contP D).uncurry_left t)
  exact ((read_ftc h z).add_const (D.V x t 0)).hasDerivWithinAt.congr
    (fun _ k => sub_eq_iff_eq_add.mp (e.primitive D ht k))
    (sub_eq_iff_eq_add.mp (e.primitive D ht hz))

theorem Evolution.flat (e : D.Evolution x) (ht : 0 ≤ t) :
    D.P x t 0 = 0 ∧ D.P x t 1 = 0 := by
  have z (S : Gauge.Strip a η C) : S.P.unitSlope x t 1 = 0 := by
    rw [Wing.unitSlope,Weak.flat,mul_one,S.P.slope_end S.initial S.speed.le _ ht]
  obtain ⟨r,l,_⟩ := e.outer D t
  obtain ⟨p,q⟩ := e.readP D ht 1 zero_le_one
  rw [r] at p
  rw [l] at q
  exact ⟨q.trans (z D.left),p.trans (z D.right)⟩

theorem Evolution.edges (e : D.Evolution x) (ht : 0 ≤ t) :
    D.G x t 0 = (D.frame x).left t ∧
      D.G x t 0 - D.G x t 1 = (D.frame x).total t := by
  have z (S : Gauge.Strip a η C) : S.P.unitFlux x t 1 = S.P.full x t (S.len t) := by
    rw [Wing.unitFlux,Weak.flat,mul_one]; rfl
  obtain ⟨r,l,_⟩ := e.outer D t
  obtain ⟨p,q⟩ := e.readG D ht 1 zero_le_one
  rw [r,z] at p
  rw [l,Pi.neg_apply,z] at q
  rw [q,p,(e.ends D ht).1,(e.ends D ht).2]
  exact ⟨rfl,by ring⟩

theorem Evolution.drift_ends (e : D.Evolution x) (ht : 0 ≤ t) :
    D.drift x t 0 = 0 ∧ D.drift x t 1 = 0 := by
  obtain ⟨j,k⟩ := e.edges D ht
  simp only [drift,← j,← k,zero_mul,one_mul]
  constructor <;> ring

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.slope
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.drift_ends
