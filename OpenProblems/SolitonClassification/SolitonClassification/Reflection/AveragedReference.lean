import SolitonClassification.Reflection.IntegralSolution

/-! # Use an averaged trajectory as a reference in the full Banach space -/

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

variable {b : Sampler V E} {p : P} {x : E} {z : ℝ → E} (r : b.Solves F U ⊤ p x z)

namespace Solves

def reference : Path E :=
  ⟨fun q => z q.2, r.continuous.comp_continuous continuous_snd.subtype_val
    (fun q => q.2.2)⟩

def center : Input P E :=
  let a : Path P := ContinuousMap.const _ p
  (a,r.reference-b.integral (post F (assemble (a,r.reference))))

theorem admissible : arguments (r.center,r.reference)∈Family.Pointwise.domain Domain U := by
  rintro _ ⟨q,rfl⟩
  exact r.domain q.2 q.2.2

theorem center_eq : b.equation F (r.center,r.reference)=0 := by
  rw [equation]
  exact sub_self _

theorem top (c : ContinuousOn F U) (t : Interval) :
    r.center.2 (⊤,t)=x := by
  let d := post F (arguments (r.center,r.reference))
  let v := b.scan d ⊤
  have k (s : ℝ) (h : s∈Icc (0:ℝ) 1) : v s=b.pick ⊤ s (F (p,z s)) := by
    unfold v d
    rw [scan,slice,post_apply c r.admissible,arguments_apply,clip,projIcc_of_mem zero_le_one h]
    rfl
  have a : IntervalIntegrable v volume 0 t := (b.scan_c d ⊤).intervalIntegrable (0:ℝ) t
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
    (r.continuous.mono (Icc_subset_Icc_right t.2.2)) (f':=v) (by
      intro s m
      have j : s∈Ioo (0:ℝ) 1 := ⟨m.1,m.2.trans_le t.2.2⟩
      rw [k s (Ioo_subset_Icc_self j)]
      exact (r.derivative _ (Ioo_subset_Icc_self j)).hasDerivAt (Icc_mem_nhds j.1 j.2)) a
  change z t-(∫ y in (0:ℝ)..(t:ℝ), v y)=x
  rw [q,sub_sub_cancel,r.init]

end Solves

end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.Solves.admissible
#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.Solves.center_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.Solves.top
