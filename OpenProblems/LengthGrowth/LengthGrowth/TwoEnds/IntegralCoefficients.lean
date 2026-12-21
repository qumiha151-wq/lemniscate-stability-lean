import LengthGrowth.TwoEnds.LocalCoefficients

/-! # A difference of triangular kernels as two products of small and bounded factors -/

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

variable {f g : ℝ → ℝ → ℝ}

variable {κ μ : ℝ → ℝ}

variable {P Q : Expression}

def accumulate (f : ℝ → ℝ → ℝ) (A : ℝ) (d : LowJet) (x : ℝ) :=
  ∫ r in (0:ℝ)..x, (f A r : ℂ) * d 0 r

theorem pull_weight (f : ℝ → ℝ → ℝ) (A x : ℝ) (v : ℂ) :
    (raised f A x : ℂ) * ((damp x : ℂ) * v) = (f A x : ℂ) * v := by
  rw [raised,Complex.ofReal_mul,mul_comm (boost x : ℂ),mul_assoc,
    ← mul_assoc (boost x : ℂ),← Complex.ofReal_mul,boost_damp,Complex.ofReal_one,one_mul]

theorem small_outer (u : Sized damp (raised f)) (v : Sized level g) :
    Acts damp (fun A d x => (f A x : ℂ) * accumulate g A d x) := by
  apply (u.on_level (v.on_level (entry 0)).integrate).congr
  intro A _ d x _ _
  exact pull_weight f A x (accumulate g A d x)

theorem small_inner (u : Sized level (raised f)) (v : Sized damp g) :
    Acts damp (fun A d x => (f A x : ℂ) * accumulate g A d x) := by
  apply (u.keep (v.on_level (entry 0)).integrate).congr
  intro A _ d x _ _
  exact pull_weight f A x (accumulate g A d x)

def integralChange (a : Profile) (A : ℝ) (d : LowJet) (x : ℝ) : ℂ :=
  (-2:ℂ) * ((gap a slope A x : ℂ) * accumulate (coeff a bulk) A d x +
    (clipped a slope A x : ℂ) * accumulate (difference a bulk) A d x)

def contactChange (a : Profile) (A : ℝ) (d : LowJet) (x : ℝ) : ℂ :=
  Complex.ofReal (-a.p 0) * ((gap a slope A x : ℂ) * tag d)

theorem integral_small (h : Matching.Front a) : Acts damp (integralChange a) := by
  obtain ⟨p,q⟩ := slope_sizes h
  obtain ⟨b,c⟩ := bulk_sizes h
  exact ((small_outer p b).add (small_inner q c)).scale (-2)

theorem contact_small (h : Matching.Front a) : Acts damp (contactChange a) := by
  unfold contactChange
  apply Acts.scale
  apply ((slope_sizes h).1.on_level contact).congr
  intro A _ d x _ _
  exact pull_weight _ _ _ _

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.integral_small
#print axioms LengthGrowth.TwoEnds.Cut.contact_small
