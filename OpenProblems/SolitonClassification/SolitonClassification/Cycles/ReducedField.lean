import SolitonClassification.Cycles.CycleCollapse

/-! # Three reduced variables with both small generator terms retained -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

abbrev Body := (ℝ × ℝ) × ℝ
abbrev Control := (ℝ × ℝ) × ℝ × ℝ
abbrev TripleWave := (Wave × Wave) × Wave
abbrev Base := Control × Body

def lift (z : Body) : State := (z.1,(z.2,0),0)
def embed (v : Base) : Reflection.Input := (v.1.1,lift v.2)
def arena := embed ⁻¹' Reflection.region

def sampler : Sampler TripleWave Body := (phaseSampler.pair phaseSampler).pair phaseSampler

def waves3 (v : Base) : TripleWave :=
  let a := v.1.2.1
  let b := v.1.2.2
  let x := v.2.1.1
  let y := v.2.1.2
  let w := v.2.2
  ((X₁ x y+(a • u+b • vW),X₂ x y+((-a) • vW+b • u)),(-w) • W x y)

def weigh3 (f : Wave) (v : TripleWave) := ((f*v.1.1,f*v.1.2),f*v.2)
def force3 (v : Base) := weigh3 (Reflection.clock (embed v)) (waves3 v)

theorem embed_cd : ContDiff ℝ ∞ embed := by unfold embed lift;fun_prop
theorem arena_open : IsOpen arena := region_open.preimage embed_cd.continuous

theorem waves3_cd : ContDiff ℝ ∞ waves3 := by
  unfold waves3 X₁ X₂ W R L
  fun_prop

theorem force3_cd : ContDiffOn ℝ ∞ force3 arena := by
  have c : ContDiff ℝ ∞ (fun v : Wave × TripleWave => weigh3 v.1 v.2) := by
    unfold weigh3
    fun_prop
  exact c.comp_contDiffOn ((clock_cd.comp embed_cd.contDiffOn
    (show MapsTo embed arena Reflection.region from fun _ h => h)).prodMk waves3_cd.contDiffOn)

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.arena_open
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.force3_cd
