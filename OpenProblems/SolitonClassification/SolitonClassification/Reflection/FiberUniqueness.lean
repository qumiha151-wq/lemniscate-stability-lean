import SolitonClassification.Reflection.FiberSolution

/-! # Uniqueness along the two compact images, including the averaged trajectory -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace Sampler
variable (b : Sampler V E)

open Family.Pointwise
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set (P × E)} {F : P × E → V}

variable {b : Sampler V E} {n : Index} {p : P} {x : E} {z w : ℝ → E}

theorem Solves.unique (a : b.Solves F U n p x z) (c : b.Solves F U n p x w)
    (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U) :
    EqOn z w (Icc (0:ℝ) 1) := by
  let L := z '' (Icc (0:ℝ) 1) ∪ w '' (Icc (0:ℝ) 1)
  have k : IsCompact L := (isCompact_Icc.image_of_continuousOn a.continuous).union
    (isCompact_Icc.image_of_continuousOn c.continuous)
  have j : ∀ y∈L, (p,y)∈U := by
    rintro _ (⟨t,h,rfl⟩|⟨t,h,rfl⟩)
    · exact a.domain t h
    exact c.domain t h
  obtain ⟨_,l⟩ := b.compact_lipschitz i s k j
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ => L)
    (v:=fun t y => b.pick n t (F (p,y))) (fun t _ => l n t)
    a.continuous a.right (fun t r => .inl (mem_image_of_mem _ (Ico_subset_Icc_self r)))
    c.continuous c.right (fun t r => .inr (mem_image_of_mem _ (Ico_subset_Icc_self r)))
    (a.init.trans c.init.symm)

end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.Solves.unique
