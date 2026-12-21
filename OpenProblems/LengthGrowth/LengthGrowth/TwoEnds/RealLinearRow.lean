import LengthGrowth.TwoEnds.InteriorPrimitive

/-! # The weighted operator is the anchored linearization on every compatible jet -/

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


variable {J : Fin 5 → ℂ}

theorem free_real (w : ℝ) (J : Fin 5 → ℂ) :
    (applyJet (-w) J).re = -(J 4).re - 5/2*(J 2).re - 2*(J 0).re - w*(J 1).re := by
  rw [applyJet, show (5/2:ℂ) = ↑(5/2:ℝ) by norm_num,show (2:ℂ) = ↑(2:ℝ) by norm_num]
  simp only [Complex.sub_re,Complex.add_re,Complex.neg_re,Complex.re_ofReal_mul]
  ring

theorem exact_real (a : Profile) (l s : ℝ) (d : LowJet) :
    let z := sample (truncated a l) s
    (exactPart a l d s).re =
      Cut.second z * (d 2 s).re + Cut.first a.w z * (d 1 s).re + Cut.zeroth z * (d 0 s).re +
      -2 * (Cut.slope z * (primitivePart (truncated a l) d s).re) +
      Cut.slope z * (-a.p 0 * (tag d).re) := by
  intro z
  rw [exactPart,Cut.row]
  simp only [Complex.add_re,Complex.re_ofReal_mul,neg_mul,Complex.neg_re,two_mul,z]

theorem linear_row (a : Profile) (hl : 1 ≤ l) (hs : s ∈ Icc 0 l) (p : OnArm l d)
    (e : ∀ i : Fin 3, d i s = J (lowIndex i)) (e₀ : row d 0 s = (J 0).re)
    (e₁ : row d 1 s = (J 1).re) (c : ℝ) :
    let K := truncated a l
    c * (applyJet (-a.w) J + exactPart a l d s).re =
      Differential.linear (K s) (deriv K s) (deriv (deriv K) s) (Quarter.G K s)
        (c*(J 0).re) (c*(J 1).re) (c*(J 2).re) (c*(J 4).re)
        (Chart.linearPart K (fun r => c * row d 0 r) (fun r => c * row d 1 r) s) := by
  dsimp only
  rw [Complex.add_re,free_real,exact_real,Chart.linear_at a p hl hs,e₀,e₁]
  obtain ⟨u,v,z,r⟩ := sample_entries (truncated a l) s
  have i : d 0 s = J 0 := e 0
  have j : d 1 s = J 1 := e 1
  have k : d 2 s = J 2 := e 2
  simp only [Cut.second,Cut.first,Cut.zeroth,Cut.slope,u,v,z,r,i,j,k,Differential.linear]
  ring

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.free_real
#print axioms LengthGrowth.TwoEnds.Motion.exact_real
#print axioms LengthGrowth.TwoEnds.Motion.linear_row
