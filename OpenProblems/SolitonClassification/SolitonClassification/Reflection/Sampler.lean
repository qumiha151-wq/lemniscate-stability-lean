import SolitonClassification.Reflection.CompactIndex

/-! # A family of linear samplers continuous after integration -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

def clip : ℝ → Interval := projIcc 0 1 zero_le_one

theorem clip_c : Continuous clip := continuous_projIcc
theorem clip_val (t : Interval) : clip t=t := projIcc_val zero_le_one _
theorem clip_zero : clip 0=0 := by rw [clip,projIcc_left];rfl
theorem clip_one : clip 1=1 := by rw [clip,projIcc_right];rfl

abbrev Path (E : Type) [TopologicalSpace E] := C(Domain,E)
abbrev Data (E : Type) [TopologicalSpace E] := C(Index,E)

def slice {E : Type} [TopologicalSpace E] (z : Path E) (n : Index) (t : ℝ) := z (n,clip t)
theorem slice_c {E : Type} [TopologicalSpace E] (z : Path E) (n : Index) :
    Continuous (slice z n) := z.continuous.comp (continuous_const.prodMk clip_c)

structure Sampler (V E : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] where
  pick : Index → ℝ → V →L[ℝ] E
  bound : ∀ n t x, ‖pick n t x‖≤‖x‖
  regular : ∀ n (v : ℝ → V), Continuous v → Continuous (fun t => pick n t (v t))
  primitive : ∀ z : Path V, Continuous (fun p : Domain =>
    ∫ t in (0:ℝ)..(p.2:ℝ), pick p.1 t (slice z p.1 t))

variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace Sampler
variable (b : Sampler V E)

def scan (z : Path V) (n : Index) (t : ℝ) := b.pick n t (slice z n t)
theorem scan_c (z : Path V) (n : Index) : Continuous (b.scan z n) :=
  b.regular n _ (slice_c z n)

end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.clip_val
#print axioms ClosedSimilarity.Limits.Selected.Family.slice_c
#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.scan_c
