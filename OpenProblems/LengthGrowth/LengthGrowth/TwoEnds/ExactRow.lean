import LengthGrowth.TwoEnds.TriangularIdentity

/-! # A single coefficient formula for both the truncated and the whole linearization -/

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

variable {u : ℝ → ℝ}

def row (w p : ℝ) (u : ℝ → ℝ) (d : LowJet) (x : ℝ) : ℂ :=
  let z := sample u x
  (second z : ℂ) * d 2 x + (first w z : ℂ) * d 1 x + (zeroth z : ℂ) * d 0 x +
    (-2:ℂ) * ((slope z : ℂ) * primitivePart u d x) +
    (slope z : ℂ) * (Complex.ofReal (-p) * tag d)

def exactPart (a : Profile) (A : ℝ) := row a.w (a.p 0) (truncated a A)

theorem full_entries (h : Matching.Front a) (x : ℝ) :
    second (sample a.k x) = c₂ (Matching.profileState a x) ∧
      first a.w (sample a.k x) = c₁ (Matching.profileState a x) ∧
      zeroth (sample a.k x) = c₀ (Matching.profileState a x) ∧
      slope (sample a.k x) = a.p x := by
  obtain ⟨k,p,q,g⟩ := sample_entries a.k x
  simp only [second,first,zeroth,slope,k,p,q,g,h.G_formula,a.k_first,(a.dp x).deriv]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem full_eq (h : Matching.Front a) (d : LowJet) (hs : 0 ≤ s) :
    row a.w (a.p 0) a.k d s = armDefect a d s := by
  obtain ⟨u,v,z,r⟩ := full_entries h s
  rw [armDefect,triangle_formula a d hs]
  simp only [row,u,v,z,r]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.full_entries
#print axioms LengthGrowth.TwoEnds.Cut.full_eq
