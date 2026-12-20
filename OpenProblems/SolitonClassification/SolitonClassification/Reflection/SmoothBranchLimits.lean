import SolitonClassification.Reflection.EveryDerivative

/-! # The height, full arc and scaled rotation extend in the count variable -/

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

def collect : Path State →L[ℝ] Data (C(Interval,State)) :=
  LinearMap.mkContinuous
    { toFun (z : Path State) := ContinuousMap.curry z
      map_add' _ _ := by rfl
      map_smul' _ _ := by rfl } 1
    (fun z => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro n
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
        fun x => z.norm_coe_le_norm (n,x))

def referencePiece (t : ℝ) : C(Interval,State) :=
  if i : 0<t then
    ⟨fun x => reference t (quarterMass t) x,
      (reference_solves i (quarterMass t)).continuous.domRestrict⟩
  else 0

theorem referencePiece_apply {t : ℝ} (h : 0<t) (x : Interval) :
    referencePiece t x=reference t (quarterMass t) x := by
  rw [referencePiece,dif_pos h];rfl

theorem series {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    Compatible height quarterMass a ∧ Compatible piece referencePiece a ∧
      Compatible scaled angle a := by
  obtain ⟨N,g,Z,A,_,w⟩ := turn_family i
  refine ⟨⟨g,w.mono fun _ k => ⟨k.arcs.height,k.arcs.graph.symm⟩,
    (on_chart w).mono fun _ k => k.2.1⟩,
    ⟨fun t => collect (Z t),?_,?_⟩,⟨A,w.mono fun _ k => ⟨k.smooth,k.limit.symm⟩,?_⟩⟩
  · filter_upwards [w] with t h
    have l : ContDiff ℝ ∞ (fun z : Path State => collect z) := by
      exact ContinuousLinearMap.contDiff (𝕜:=ℝ) (n:=∞) (E:=Path State) (F:=Data (C(Interval,State))) collect
    refine ⟨l.contDiffAt.comp t h.arcs.smooth,?_⟩
    apply ContinuousMap.ext
    intro x
    rw [referencePiece_apply h.arcs.ratio.1]
    have e := h.arcs.top x.property
    rw [slice,clip_val] at e
    exact e.symm
  · filter_upwards [on_chart w] with x h
    apply ContinuousMap.ext
    intro t
    change (branch x.1 x.2).z t=Z x.2 (x.1,t)
    rw [h.2.2,slice,clip_val]
  filter_upwards [on_chart w,(eventually_ge_atTop N).prod_mk w] with x h k
  rw [scaled,angleOf,Journey.turn,h.2.2,k.2.formula x.1 k.1];rfl

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.series
