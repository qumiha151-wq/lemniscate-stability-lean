import SolitonClassification.Reflection.FiberUniqueness

/-! # The path equation gives trajectories on every unmodified fiber -/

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

variable {a : Input P E} {z : Path E} (c : ContinuousOn F U)
    (h : arguments (a,z)∈domain Domain U) (j : b.equation F (a,z)=0)
    {n : Index} {p : P} {x : E} (k : ∀ t : Interval, a.1 (n,t)=p)
    (m : ∀ t : Interval, a.2 (n,t)=x)

include h j k m c

theorem solves_of_equation : b.Solves F U n p x (slice z n) := by
  let d := post F (arguments (a,z))
  have q (t : ℝ) : b.scan d n t=b.pick n t (F (p,slice z n t)) := by
    rw [scan,slice,show d=post F (arguments (a,z)) from rfl,post_apply c h,arguments_apply,k]
    rfl
  have e (t : ℝ) (v : t∈Icc (0:ℝ) 1) :
      slice z n t=(∫ y in (0:ℝ)..t, b.scan d n y)+x := by
    have r := DFunLike.congr_fun j (n,clip t)
    change z (n,clip t)-b.integral d (n,clip t)-a.2 (n,clip t)=0 at r
    rw [m,integral_eq,sub_eq_zero,sub_eq_iff_eq_add',clip,projIcc_of_mem zero_le_one v] at r
    rw [slice,clip,projIcc_of_mem zero_le_one v];exact r
  refine ⟨by rw [e 0 (by simp),intervalIntegral.integral_same,zero_add],?_,?_⟩
  · intro t _
    have y := h (mem_range_self (n,clip t))
    rw [arguments_apply,k] at y
    exact y
  intro t v
  have u := b.scan_c d n
  have w := intervalIntegral.integral_hasDerivAt_right (u.intervalIntegrable 0 t)
    (u.stronglyMeasurableAtFilter _ _) u.continuousAt
  rw [←q]
  exact (w.add_const x).hasDerivWithinAt.congr e (e t v)

end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.solves_of_equation
