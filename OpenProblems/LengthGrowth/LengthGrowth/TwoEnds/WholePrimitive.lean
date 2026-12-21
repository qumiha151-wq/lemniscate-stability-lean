import LengthGrowth.TwoEnds.WholeSlope

/-! # The length rate and the primitive that determines tangential transport -/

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

def potential (x : Sources) (t z : ℝ) := Wing.energy (D.V x t z) (D.P x t z)
def corrected (x : Sources) (t z : ℝ) := D.G x t z + D.V x t z * D.P x t z

theorem Evolution.potential (e : D.Evolution x) (t : ℝ) : Continuous (D.potential x t) :=
  (((e.contP D).uncurry_left t).pow 2).add
    ((continuous_const.sub (((e.contV D).uncurry_left t).pow 4)).div_const _)

theorem Evolution.stored (e : D.Evolution x) (ht : 0 ≤ t) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    D.corrected x t z - D.corrected x t 0 =
      ∫ y in (0:ℝ)..z, (D.frame x).width t * D.potential x t y := by
  refine e.left_integral D (e.potential D t) ?_ ?_
    (D.right.integrated_flux e.coupled.fixed.1 t) (D.left.integrated_flux e.coupled.fixed.1 t) hz
  · intro s hs
    obtain ⟨h,g⟩ := e.readV D ht s hs
    obtain ⟨p,q⟩ := e.readP D ht s hs
    obtain ⟨u,v⟩ := e.readG D ht s hs
    simp only [System.corrected,h,g,p,q,u,v,Pi.neg_apply]
    exact ⟨trivial,by ring⟩
  intro s hs
  obtain ⟨h,g⟩ := e.readV D ht s hs
  obtain ⟨p,q⟩ := e.readP D ht s hs
  simp [System.potential,Wing.energy,h,g,p,q]
  ring

theorem Evolution.total (e : D.Evolution x) (ht : 0 ≤ t) :
    (D.frame x).total t = -∫ y in (0:ℝ)..1, (D.frame x).width t * D.potential x t y := by
  rw [← e.stored D ht (right_mem_Icc.mpr zero_le_one),corrected,corrected,
    (e.flat D ht).1,(e.flat D ht).2,← (e.edges D ht).2]
  ring

theorem Evolution.transport (e : D.Evolution x) (ht : 0 ≤ t) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    D.drift x t z = -(D.V x t z * D.P x t z) +
      (∫ y in (0:ℝ)..z, (D.frame x).width t * D.potential x t y) + z * (D.frame x).total t := by
  rw [← e.stored D ht hz,corrected,corrected,(e.flat D ht).1,drift,(e.edges D ht).1]
  ring

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.total
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.transport
