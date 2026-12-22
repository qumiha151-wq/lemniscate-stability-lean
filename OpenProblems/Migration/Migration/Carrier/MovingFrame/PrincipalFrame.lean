import Migration.Carrier.MovingFrame.SystemReadout

/-! # The induced law for a smooth moving principal frame -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

structure Frame (a b d : ℝ) where
  R : Mat
  S : Mat
  c : ℝ × ℝ → ℝ
  rate : Rate c a b d

namespace Frame
variable (F : Frame a b d) (P : System)

def first : Mat :=
  plus (plus (compose P.A (dx F.R)) (compose P.A (dx F.R))) (compose P.B F.R)

def zeroth : Mat :=
  minus (plus (plus (compose P.A (dx (dx F.R))) (compose P.B (dx F.R)))
    (compose P.C F.R)) (dt F.R)

def law : Law a b d :=
  ⟨F.c,F.rate,compose F.S (F.first P),compose F.S (F.zeroth P)⟩

structure Diagonalizes (F : Frame a b d) (P : System) : Prop where
  cancel : ∀ t ∈ Icc a b, ∀ x v, act F.R t x (act F.S t x v) = v
  leading : ∀ t ∈ Icc a b, ∀ x v,
    act P.A t x (act F.R t x v) = act F.R t x (act (F.law P).leading t x v)

def transformed (t x : ℝ) (v w z : Vec) :=
  P.action t x (act F.R t x v) (act (dx F.R) t x v + act F.R t x w)
    ((act (dx (dx F.R)) t x v + act (dx F.R) t x w) +
      (act (dx F.R) t x w + act F.R t x z))

end Frame

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.law
