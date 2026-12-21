import LengthGrowth.TwoEnds.LoadValues

/-! # All five weighted terms of the curvature remainder in one real forcing -/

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

def terms (x : Sources) : Forcing :=
  P.piece 0 x + P.piece 1 x + P.piece 2 x + P.piece 3 x + P.piece 4 x

def sampleJet (x : Sources) (t s : ℝ) (i : Fin 5) := ((P.space x).1 i t s).re

def jet (x : Sources) (t s : ℝ) (i : Fin 5) :=
  P.sign * exp (-η*t) * P.sampleJet x t s i

theorem product_jet (x : Sources) (t s : ℝ) :
    P.product x t s (P.jet x t s) =
      P.sign * exp (-η*t) * P.product x t s (P.sampleJet x t s) := by
  unfold product jet
  ring

end Wing

namespace Gauge

theorem gain_terms (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C) :
    Gain 2 (fun (S : Strip a η C) => S.P.terms) := by
  have g (i : Fin 5) : Gain 2 (fun (S : Strip a η C) => S.P.piece i) :=
    ⟨fun S => S.P.piece_zero i,fun S _ hx => (S.piece_real i hx).2,piece_bound h k c i⟩
  exact ((((g 0).add (g 1)).add (g 2)).add (g 3)).add (g 4)

theorem terms_value (S : Strip a η C) (hx : S.In x) :
    Value S.len (S.P.terms x) (fun t s => S.P.product x t s (S.P.sampleJet x t s)) := by
  have g := fun i => piece_value S i hx
  exact ((((g 0).add (g 1)).add (g 2)).add (g 3)).add (g 4)

theorem terms_small (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∀ S : Strip a η C, S.R = R → SmallMap R S.P.terms :=
  (gain_terms h k c).small

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.product_jet
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.gain_terms
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.terms_value
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.terms_small
