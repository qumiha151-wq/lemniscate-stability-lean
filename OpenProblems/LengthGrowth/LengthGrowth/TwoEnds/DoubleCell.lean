import LengthGrowth.TwoEnds.EvolutionAxis
import LengthGrowth.ActualFlow.LoopDrift

/-! # A four-period parameter and the signed unit coordinate common to every reflected row -/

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

namespace Neumann


variable {z u σ : ℝ}

def twin (r : ℕ) (f : ℝ → ℝ) (z : ℝ) := arcFold r f (z/2)

theorem twin_period (r : ℕ) (f : ℝ → ℝ) : Function.Periodic (twin r f) 4 := by
  intro x
  rw [twin,show (x+4)/2 = x/2+2 by ring,arcFold_two,twin]

theorem twin_first (r : ℕ) (f : ℝ → ℝ) (h : z ∈ Icc (0:ℝ) 2) :
    twin r f z = f (z/2) :=
  arcFold_eq r f ⟨div_nonneg h.1 (by norm_num),by linarith [h.2]⟩

structure Cell (z u σ : ℝ) : Prop where
  mem : u ∈ Icc (0:ℝ) 1
  sign : σ = 1 ∨ σ = -1
  shift : ∃ k : ℤ, z/2 = σ*u+2*k
  fold : ∀ r f, twin r f z = σ^r*f u

theorem cell (z : ℝ) : ∃ u σ, Cell z u σ := by
  obtain ⟨k,h⟩ := arcMirror_cell (z/2)
  let v := z/2-2*(k:ℝ)
  have e (r : ℕ) (f : ℝ → ℝ) : twin r f z = arcFold r f v := by
    rw [← arcFold_shift r f v k,show v+2*k = z/2 by dsimp [v];ring,twin]
  by_cases j : v ≤ 1
  · refine ⟨v,1,⟨h.1,j⟩,.inl rfl,⟨k,by dsimp [v];ring⟩,?_⟩
    intro r f
    rw [e,arcFold_eq _ _ (show v ∈ Icc (0:ℝ) 1 from ⟨h.1,j⟩),one_pow,one_mul]
  have p : v < 2 := h.2
  have i : ⌊v/2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  refine ⟨2-v,-1,⟨by linarith,by linarith⟩,.inr rfl,
    ⟨k+1,by dsimp [v];push_cast;ring⟩,?_⟩
  intro r f
  simp [e,arcFold,i,j]

theorem Cell.sq (h : Cell z u σ) : σ^2 = 1 := by
  rcases h.sign with rfl|rfl <;> norm_num

theorem Cell.even (h : Cell z u σ) (f : ℝ → ℝ) : twin 0 f z = f u := by
  rw [h.fold,pow_zero,one_mul]

theorem Cell.odd (h : Cell z u σ) (f : ℝ → ℝ) : twin 1 f z = σ*f u := by
  rw [h.fold,pow_one]

end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.cell
