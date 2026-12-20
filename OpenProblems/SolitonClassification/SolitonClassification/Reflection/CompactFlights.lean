import SolitonClassification.Reflection.DifferentLimits

/-! # Extending the full physical input to the averaged endpoint in the count variable -/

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

namespace Timing
open Axes Oval

variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

theorem small_limit : Tendsto (fun j => (P j).ε) atTop (𝓝 0) := by
  have k : Tendsto (fun j => (P j).j) atTop atTop :=
    tendsto_id.congr' (s.index.mono fun _ e => e.symm)
  exact s.height.div_atTop (span_large.comp k)

theorem state_limit (x : Interval) :
    Tendsto (fun u : ℕ × Interval => (P u.1).z u.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (reference a (quarterMass a) x)) := by
  obtain ⟨Z,k,e⟩ := s.paths
  rw [←k x.property]
  have v : slice Z ⊤ x=Z (⊤,x) := by rw [slice,clip_val]
  rw [v]
  have h : Tendsto (fun u : ℕ × Interval => ((u.1:Index),u.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (⊤,x)) :=
    (ENat.tendsto_natCast_nhds_top.comp tendsto_fst).prodMk_nhds tendsto_snd
  apply ((Z.continuous.tendsto _).comp h).congr'
  filter_upwards [tendsto_fst.eventually e] with u w
  rw [w,slice,clip_val];rfl

omit s in
def input (a : ℝ) (P : ℕ → Journey) (u : Domain) : Input :=
  ENat.recTopCoe ((quarterMass a,0),reference a (quarterMass a) u.2)
    (fun j => (((P j).H,(P j).ε),(P j).z u.2)) u.1

theorem input_c : Continuous (input a P) := by
  apply continuous_family
  · intro n
    induction n using ENat.recTopCoe with
    | top => exact continuous_const.prodMk (reference_solves s.ratio.1 (quarterMass a)).continuous.domRestrict
    | coe n => exact continuous_const.prodMk (P n).hits.ode.continuous.domRestrict
  intro x
  exact ((s.height.comp tendsto_fst).prodMk_nhds
    ((small_limit s).comp tendsto_fst)).prodMk_nhds (state_limit s x)

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.small_limit
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.input_c
