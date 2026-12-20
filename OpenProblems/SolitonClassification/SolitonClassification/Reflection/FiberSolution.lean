import SolitonClassification.Reflection.PathInvertibility

/-! # A finite or limiting trajectory with one-sided endpoint derivatives -/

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

structure Solves (F : P × E → V) (U : Set (P × E)) (n : Index)
    (p : P) (x : E) (z : ℝ → E) : Prop where
  init : z 0=x
  domain : ∀ t∈Icc (0:ℝ) 1, (p,z t)∈U
  derivative : ∀ t∈Icc (0:ℝ) 1, HasDerivWithinAt z (b.pick n t (F (p,z t))) (Icc 0 1) t

variable {b : Sampler V E} {n : Index} {p : P} {x : E} {z : ℝ → E}
    (a : b.Solves F U n p x z)
include a

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem Solves.continuous : ContinuousOn z (Icc (0:ℝ) 1) :=
  fun _ h => (a.derivative _ h).continuousWithinAt

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem Solves.right (t : ℝ) (h : t∈Ico (0:ℝ) 1) :
    HasDerivWithinAt z (b.pick n t (F (p,z t))) (Ici t) t :=
  (a.derivative t (Ico_subset_Icc_self h)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem h)

omit a in
theorem compact_lipschitz (b : Sampler V E) (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U)
    {L : Set E} (c : IsCompact L) (d : ∀ y∈L, (p,y)∈U) :
    ∃ K, ∀ n t, LipschitzOnWith K (fun y => b.pick n t (F (p,y))) L := by
  have j := c.image (show Continuous (fun y : E => (p,y)) from continuous_const.prodMk continuous_id')
  have l : LocallyLipschitzOn ((fun y => (p,y)) '' L) F := by
    rintro _ ⟨y,m,rfl⟩
    obtain ⟨K,t,w,g⟩ := ((s.contDiffAt (i.mem_nhds (d y m))).of_le
      (show (1:ℕ∞ω)≤∞ by simp)).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds w,g⟩
  obtain ⟨K,k⟩ := l.exists_lipschitzOnWith_of_compact j
  refine ⟨K,fun n t => LipschitzOnWith.of_dist_le_mul fun y m z r => ?_⟩
  have h := k.dist_le_mul _ (mem_image_of_mem (fun y => (p,y)) m)
    _ (mem_image_of_mem (fun y => (p,y)) r)
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm] at h
  rw [dist_eq_norm,←map_sub]
  exact (b.bound _ _ _).trans h

end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.Solves.right
#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.compact_lipschitz
