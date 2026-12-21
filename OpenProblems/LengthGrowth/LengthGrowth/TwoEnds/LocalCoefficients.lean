import LengthGrowth.TwoEnds.MovingCoefficients

/-! # All polynomial coefficients, including the two factors of the triangular kernel -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

variable {F : (Fin 4 → ℝ) → ℝ}

abbrev State := Fin 4 → ℝ

def second (z : State) := 5/2 * (1 - z 0 ^ 2)
def first (w : ℝ) (z : State) := z 3 + w - 7*z 0*z 1
def zeroth (z : State) := 5/2 * (1 - z 0 ^ 4) - 5*z 0*z 2 - 2*z 1^2
def slope (z : State) := z 1
def bulk (z : State) := z 2 + z 0^3

theorem local_sizes (h : Matching.Front a) :
    Sized damp (gap a second) ∧ Sized damp (gap a (first a.w)) ∧ Sized damp (gap a zeroth) :=
  ⟨(gap_size h (F := second) (by unfold second; fun_prop) (by simp [second,limitState])).1,
   (gap_size h (F := first a.w) (by unfold first; fun_prop) (by simp [first,limitState])).1,
   (gap_size h (F := zeroth) (by unfold zeroth; fun_prop) (by simp [zeroth,limitState])).1⟩

theorem slope_sizes (h : Matching.Front a) :
    Sized damp (raised (gap a slope)) ∧ Sized level (raised (clipped a slope)) :=
  (gap_size h (F := slope) (by unfold slope; fun_prop) (by simp [slope,limitState])).2

theorem bulk_sizes (h : Matching.Front a) :
    Sized level (coeff a bulk) ∧ Sized damp (difference a bulk) :=
  bulk_size h (by unfold bulk; fun_prop)

def localChange (a : Profile) (A : ℝ) (d : LowJet) (x : ℝ) : ℂ :=
  (gap a second A x : ℂ) * d 2 x + (gap a (first a.w) A x : ℂ) * d 1 x +
    (gap a zeroth A x : ℂ) * d 0 x

theorem local_small (h : Matching.Front a) : Acts damp (localChange a) := by
  obtain ⟨p,q,r⟩ := local_sizes h
  exact ((p.on_level (entry 2)).add (q.on_level (entry 1))).add (r.on_level (entry 0))

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.local_small
#print axioms LengthGrowth.TwoEnds.Cut.slope_sizes
#print axioms LengthGrowth.TwoEnds.Cut.bulk_sizes
