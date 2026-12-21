import LengthGrowth.TwoEnds.OperatorFactors

/-! # The five multiplier coefficients and the remaining continuous source -/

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

open Differential

def invJ (x : Sources) (t s : ℝ) := (jac (lengthAt l a.w t) (P.move x t) s)⁻¹

def deform (i : ℕ) (x : Sources) (t s : ℝ) :=
  Chart.change i (lengthAt l a.w t) (P.move x t) s

def coefficient (i : Fin 5) (x : Sources) (t s : ℝ) :=
  let K := truncated a (lengthAt l a.w t)
  let u := P.low x 0 t s
  let v := P.low x 1 t s
  let z := P.invJ x t s
  let b := P.deform 2 x t s
  let c := P.deform 3 x t s
  let f := P.deform 4 x t s
  ![c0 (K s) (deriv (deriv K) s) u,
    c1 (K s) (deriv K s) (Quarter.G K s) u v z b c f (P.variation x t s) (P.transport x t s),
    c2 (K s) u z b c,c3 z b,c4 z] i

def extra (x : Sources) (t s : ℝ) :=
  deriv (truncated a (lengthAt l a.w t)) s * P.pairTerm x t s

def product (x : Sources) (t s : ℝ) (j : Fin 5 → ℝ) :=
  P.coefficient 0 x t s * j 0 + P.coefficient 1 x t s * j 1 +
  P.coefficient 2 x t s * j 2 + P.coefficient 3 x t s * j 3 +
  P.coefficient 4 x t s * j 4

def remainder (x : Sources) (t s : ℝ) (j : Fin 5 → ℝ) := P.product x t s j + P.extra x t s

def lin (x : Sources) (t s : ℝ) (j : Fin 5 → ℝ) :=
  let K := truncated a (lengthAt l a.w t)
  Differential.linear (K s) (deriv K s) (deriv (deriv K) s) (Quarter.G K s)
    (j 0) (j 1) (j 2) (j 4) (P.first x t s)

def physical (x : Sources) (t s : ℝ) (j : Fin 5 → ℝ) :=
  let K := truncated a (lengthAt l a.w t)
  let z := P.invJ x t s
  let b := P.deform 2 x t s
  let c := P.deform 3 x t s
  let f := P.deform 4 x t s
  generator (K s + j 0) (deriv K s + z*j 1)
    (deriv (deriv K) s + Differential.second z b (j 1) (j 2))
    (iteratedDeriv 4 K s + fourth z b c f (j 1) (j 2) (j 3) (j 4)) (P.full x t s)
    + P.transport x t s * (deriv K s + z*j 1)

theorem isolated (hl : 1 ≤ l) (hw : 0 ≤ a.w) (x : Sources) (t : ℝ) (hs : 0 ≤ s) :
    deriv (truncated a (lengthAt l a.w t)) s * (P.rest x t s + P.transport x t s) =
      P.extra x t s := by
  rw [mul_add,P.core_product hl hw _ _ hs,transport,
    no_center_transport a (hl.trans (length_min hw _ _)),add_zero]
  rfl

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.isolated
