import LengthGrowth.TwoEnds.MultiplierDifference

/-! # The five spacetime multipliers on the exact solution family -/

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

def capped (i : Fin 5) (x : Sources) :=
  Gauge.clamp (lengthAt l a.w) (P.coefficient i x)

def piece (i : Fin 5) (x : Sources) :=
  Gauge.act (P.capped i x) ((P.space x).1 i)

theorem piece_zero (i : Fin 5) : P.piece i 0 = 0 := by
  rw [piece,map_zero]
  exact Gauge.act_zero _

end Wing
namespace Gauge

variable (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C)

def weight (S : Strip a η C) := S.R * sizeAt S.R

include h k c in
theorem caps (i : Fin 5) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : Strip a η C) x y, S.In x → S.In y → ∀ t s,
      Pair (S.ratio x y) (A * weight S) (S.P.capped i x t s) (S.P.capped i y t s) := by
  obtain ⟨A,e,b⟩ := (coefficients h k c i).bound
  refine ⟨A,e,fun S x y hx hy t s => ?_⟩
  exact b S x y hx hy (max t 0) (le_max_right _ _) (min (max s 0) (S.len (max t 0)))
    ⟨le_min (le_max_right _ _) (zero_le_one.trans (S.length _)),min_le_right _ _⟩

namespace Strip
variable (S : Strip a η C)

theorem cap_cont (i : Fin 5) (hx : S.In x) :
    Continuous (Function.uncurry (S.P.capped i x)) :=
  clamp_cont S.len_cont ((coefficients S.front S.weight S.cost i).cont S x hx)

theorem piece_real (i : Fin 5) (hx : S.In x) :
    Multiplication (S.P.capped i x) ((S.P.space x).1 i) (S.P.piece i x) ∧
      Edge.realLoad (S.P.piece i x) = S.P.piece i x := by
  obtain ⟨A,_,e⟩ := caps S.front S.weight S.cost i
  have j := e S x x hx hx
  have p := act_spec (S.cap_cont i hx) (j 0 0).nonneg (fun t s => (j t s).left)
    ((S.P.space x).1 i)
  exact ⟨p.1,p.2.2 ((S.P.domain x).realSpace i)⟩

end Strip
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.piece_zero
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.caps
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.piece_real
