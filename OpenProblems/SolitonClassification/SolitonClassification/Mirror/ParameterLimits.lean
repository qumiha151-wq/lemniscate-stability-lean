import SolitonClassification.Mirror.OrientedLimits

/-! # Both shooting parameters approach a common uniqueness neighborhood -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

namespace LongSeries
variable {δ : ℝ} {N : ℕ} {p : ℕ → Profile} {M : ℕ → ℕ} (v : LongSeries δ N p M)
include v

theorem parameters {x : ℕ → ℝ} {σ t : ℝ} (h : Sign σ) (i : Axis t)
    (b : Tendsto (fun n => measures (p n) (x n)) atTop (𝓝 (0,σ*t,level t))) :
    Tendsto (fun n => (M n,σ*markRatio (p n) (x n),markTime (p n) (x n) (M n)))
      atTop (localAt (2*N) t) := by
  have l : 0<level t := div_pos one_pos (ceiling_pos t)
  have u : Tendsto (fun n => markRatio (p n) (x n)) atTop (𝓝 (σ*t)) := b.snd_nhds.fst_nhds
  have w : Tendsto (fun n => (p n).slow.w (x n)) atTop (𝓝 (level t)) := b.snd_nhds.snd_nhds
  have y := u.const_mul σ
  rw [←mul_assoc,←sq,h.sq,one_mul] at y
  have k := v.mass.div w l.ne'
  rw [corrected_time i] at k
  simp_rw [time_eq]
  exact v.many.prodMk (y.prodMk_nhds k)

theorem localizes {x : ℕ → ℝ} (o : ∀ n, Origin (p n) (x n))
    {σ : ℝ} (h : Sign σ) (r : ∀ n, (p n).rotation=σ*N*(2*π)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t, Axis t ∧
      Tendsto (fun n => (p (φ n)).slow.w (x (φ n))) atTop (𝓝 (level t)) ∧
      Tendsto (fun n => (M (φ n),σ*markRatio (p (φ n)) (x (φ n)),
        markTime (p (φ n)) (x (φ n)) (M (φ n)))) atTop (localAt (2*N) t) := by
  obtain ⟨φ,j,t,i,b⟩ := v.marked o h r
  exact ⟨φ,j,t,i,b.snd_nhds.snd_nhds,(v.extract j).parameters (x:=x ∘ φ) h i b⟩

end LongSeries

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.LongSeries.parameters
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.LongSeries.localizes
