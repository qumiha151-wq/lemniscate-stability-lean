import SolitonClassification.Reflection.ChartEquality

/-! # Smooth dependence of the entire normalized initial arc and of the true rotation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Series

def height (j : ℕ) (t : ℝ) := (branch j t).H
def angleOf (j : ℕ) (t : ℝ) := (branch j t).turn
def scaled (j : ℕ) (t : ℝ) := (j:ℝ)^2*(angleOf j t/π-1)
def piece (j : ℕ) (t : ℝ) : C(Interval,State) :=
  ⟨fun x => (branch j t).z x,(branch j t).hits.ode.continuous.domRestrict⟩

structure Smooth (j : ℕ) (t : ℝ) : Prop where
  selected : Chosen j t (branch j t)
  h : ContDiffAt ℝ ∞ (height j) t
  path : ContDiffAt ℝ ∞ (piece j) t
  turn : ContDiffAt ℝ ∞ (angleOf j) t
  reading : ContDiffAt ℝ ∞ (scaled j) t

theorem smooth_chart {g A : Heights} {Z : Pieces} {N j : ℕ} {t : ℝ}
    (h : Turning g Z A N t) (c : ∀ᶠ a in 𝓝 t, Chart g Z j a) :
    Smooth j t := by
  have b : ContDiffAt ℝ ∞ (piece j) t := by
    refine ((fiber (E:=State) j).contDiff.contDiffAt.comp t h.arcs.smooth).congr_of_eventuallyEq ?_
    filter_upwards [c] with x k
    apply ContinuousMap.ext
    intro y
    change (branch j x).z y=Z x (j,y)
    rw [k.2.2,slice,clip_val]
  have v : ContDiffAt ℝ ∞ (angleOf j) t :=
    contDiffAt_const.mul (((getPsi.contDiff.contDiffAt).comp t
      ((ContinuousMap.evalCLM ℝ (1:Interval) (M:=State)).contDiff.contDiffAt.comp t b)))
  refine ⟨c.self_of_nhds.1,?_,b,v,?_⟩
  · exact ((ContinuousMap.evalCLM ℝ (j:Index) (M:=ℝ)).contDiff.contDiffAt.comp t
      h.arcs.height).congr_of_eventuallyEq (c.mono fun _ e => e.2.1)
  exact contDiffAt_const.mul ((v.div_const π).sub contDiffAt_const)

theorem smooth_near {a : ℝ} (i : a∈Ioo (0:ℝ) 1) : ∀ᶠ x in near a, Smooth x.1 x.2 := by
  obtain ⟨N,g,Z,A,_,w⟩ := turn_family i
  filter_upwards [localize (on_chart w),tendsto_snd.eventually w] with x k h
  exact smooth_chart h k

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.smooth_near
