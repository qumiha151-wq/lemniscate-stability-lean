import LengthGrowth.TwoEnds.ArcWeakLimit

/-! # The full reflected position and the disk bound under reflection -/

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


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

variable {j : ℤ} {u σ : ℝ}

variable {Z : ℝ → ℝ → ℝ}

open LengthGrowth.Winding
variable {f : ℂ → ℝ}

def fullPlace := Winding.position M.loopX M.loopY

theorem full_periodic (t : ℝ) : Function.Periodic (M.fullPlace t) 4 := by
  intro z
  simp only [fullPlace,Winding.position,(M.closed t).1 z,(M.closed t).2 z]

theorem Aligned.full_cont (h : M.Aligned j) (ht : 0 < t) : Continuous (M.fullPlace t) :=
  (Complex.continuous_ofReal.comp (h.smooth M ht).1.continuous).add
    ((Complex.continuous_ofReal.comp (h.smooth M ht).2.continuous).mul continuous_const)

theorem full_lower (t : ℝ) (i : z ∈ Icc (0:ℝ) 2) :
    M.fullPlace t z = M.locus t (z/2) := by
  rw [fullPlace,locus,Winding.position,Winding.position,loopX,loopY,
    twin_first _ _ i,twin_first _ _ i]

theorem Aligned.full_upper (h : M.Aligned j) (ht : 0 ≤ t) (i : z ∈ Icc (2:ℝ) 4) :
    M.fullPlace t z = -conj (M.locus t ((4-z)/2)) := by
  have p := h.boundary M ht
  rw [fullPlace,locus,Winding.position,Winding.position,loopX,loopY,
    twin_back (fun _ => ⟨p.1,p.2.1⟩) i,twin_back (by simp) i]
  simp [Complex.conj_I]
  ring

theorem full_bound (t : ℝ) (h : ∀ z ∈ Icc (0:ℝ) 1, ‖M.locus t z‖ ≤ R) (z : ℝ) :
    ‖M.fullPlace t z‖ ≤ R := by
  obtain ⟨u,σ,c⟩ := cell z
  rw [fullPlace,Winding.position,loopX,loopY,c.fold,c.fold,pow_zero,one_mul,pow_one]
  rcases c.sign with rfl|rfl
  · rw [one_mul]
    exact h u c.mem
  have e : ((-1*M.X t u:ℝ):ℂ) + (M.height t u:ℂ)*Complex.I = -conj (M.locus t u) := by
    simp [locus,Winding.position,Complex.conj_I]
    ring
  rw [e,norm_neg,RCLike.norm_conj]
  exact h u c.mem

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.full_bound
