import Migration.FlowLabel
import Migration.WavePrimitives
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Plane.Inverse
/-- Time derivative of a primitive on any oriented finite interval. -/
theorem vary_integral {f g : ℝ → ℝ → ℝ}
    (hf : ∀ t, Continuous (f t)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ t q, HasDerivAt (fun u => f u q) (g t q) t) (t q : ℝ) :
    HasDerivAt (fun u => int (f u) q) (int (g t) q) t := by
  have hc := (isCompact_Icc (a := t-1) (b := t+1)).prod (isCompact_uIcc (a := (0:ℝ)) (b := q))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have gc : Continuous (g t) := hg.comp (continuous_const.prodMk continuous_id)
  have hmem : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := f) (F' := g) (a := 0) (b := q) (bound := fun _ => B)
    hmem (Filter.Eventually.of_forall (fun u => (hf u).aestronglyMeasurable))
    ((hf t).intervalIntegrable ..) gc.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable ..) ?_).2
  · exact Filter.Eventually.of_forall (fun x hx s hs => hB (s,x) ⟨hs,hx.1.le,hx.2⟩)
  · exact Filter.Eventually.of_forall (fun x _ s _ => hd s x)

/-- A positive density m and label velocity β obey one local conservation law. -/
structure Current where
  m : ℝ → ℝ → ℝ
  β : ℝ → ℝ → ℝ
  dm : ℝ → ℝ → ℝ
  pos : ∀ t q, 0 < m t q
  field : ∀ t, Continuous (m t)
  base : Continuous (fun t => m t 0 * β t 0)
  derivative : Continuous (Function.uncurry dm)
  spatial : ∀ t q, HasDerivAt (fun z => m t z * β t z) (dm t q) q
  temporal : ∀ t q, HasDerivAt (fun u => m u q) (dm t q) t

namespace Current
variable (p : Current) (t q : ℝ)

def offset := int (fun r => p.m r 0 * p.β r 0) t
def a := p.offset t + int (p.m t) q

theorem ax : HasDerivAt (p.a t) (p.m t q) q :=
  (apply_int (p.field t) q).const_add _

theorem atime : HasDerivAt (fun r => p.a r q) (p.m t q * p.β t q) t := by
  have g : Continuous (p.dm t) := p.derivative.comp (continuous_const.prodMk continuous_id)
  have b := integrate g (p.spatial t) q
  rw [b]
  exact (apply_int p.base t).add (vary_integral p.field p.derivative p.temporal t q)

def label : Label := ⟨p.a,p.m,p.β,p.dm,p.pos,p.ax,p.atime,p.temporal,p.spatial⟩
end Current

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.vary_integral
#print axioms MigrationGeometry.Chart.Current.label
