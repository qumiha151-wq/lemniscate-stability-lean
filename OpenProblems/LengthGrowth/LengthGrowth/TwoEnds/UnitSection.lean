import LengthGrowth.TwoEnds.ScaleTower

/-! # The intrinsic generator in each fixed outward parameter -/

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


open Chart
namespace Wing
variable (P : Wing l a.w η C)

open Grid

open Arc
variable {p q r : ℝ → ℝ}

def unitSlope (x : Sources) := Weak.flat l a.w (P.slope x)
def unitFlux (x : Sources) := Weak.flat l a.w (P.full x)

theorem Slice.equation_unit (v : P.Slice x t p q r) (h : 1 ≤ lengthAt l a.w t) :
    let A := lengthAt l a.w t
    ∀ᵐ u ∂endMeasure 1, P.unitRate x t u =
      Differential.generator (P.unitValue x t u) (P.unitSlope x t u)
        (scale A p u) (scale A r u) (P.unitFlux x t u) +
          (P.panel x).Y t u * P.unitSlope x t u := by
  intro A
  filter_upwards [pass_scale_ae h v.equation] with u e
  rw [P.panel_speed _ _ _ h]
  simp only [unitRate,Weak.velocity,Weak.flat,dot,spatialRate,unitSlope,unitValue,unitFlux,Arc.scale]
  dsimp only [A]
  rw [e]
  ring

theorem Slice.tower_unit (v : P.Slice x t p q r) (h : 1 ≤ lengthAt l a.w t) :
    let A := lengthAt l a.w t
    Tower 1 ((P.panel x).J t) (P.unitValue x t) (P.unitSlope x t)
      (scale A p) (scale A q) (scale A r) :=
  v.chain.scaled h (fun u => P.panel_jac x t u h)

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.Slice.equation_unit
