import LengthGrowth.TwoEnds.IntervalOperator

/-! # Bundle the first three space-time coordinates as one L² path in the low jet space -/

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

abbrev LowPath := Lp LowJet 2 half

def inject (i : Fin 3) : H →L[ℂ] LowJet :=
  ContinuousLinearMap.single ℂ (fun _ : Fin 3 => H) i

def component (i : Fin 3) : Fields →L[ℂ] Forcing :=
  (ContinuousLinearMap.proj (lowIndex i)).comp
    (ContinuousLinearMap.fst ℂ (Fin 5 → Forcing) Forcing)

def column (i : Fin 3) : Fields →L[ℂ] LowPath :=
  ((inject i).compLpL 2 half).comp (component i)

def collect : Fields →L[ℂ] LowPath := column 0 + column 1 + column 2

theorem column_ae (i : Fin 3) (Y : Fields) :
    ⇑(column i Y) =ᵐ[half] fun t => inject i (Y.1 (lowIndex i) t) :=
  (inject i).coeFn_compLp (Y.1 (lowIndex i))

theorem collect_ae (Y : Fields) : ⇑(collect Y) =ᵐ[half] lowField Y.1 := by
  change ⇑(column 0 Y + column 1 Y + column 2 Y) =ᵐ[half] _
  filter_upwards [Lp.coeFn_add (column 0 Y + column 1 Y) (column 2 Y),
    Lp.coeFn_add (column 0 Y) (column 1 Y),column_ae 0 Y,column_ae 1 Y,column_ae 2 Y]
    with t e f h i j
  rw [e,Pi.add_apply,f,Pi.add_apply,h,i,j]
  ext1 k
  fin_cases k <;> simp [inject,lowField]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.collect_ae
