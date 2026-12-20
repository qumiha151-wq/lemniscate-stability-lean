import SolitonClassification.Sheets.ManyPeriods

/-! # Track the continuous stress angle together with the reduced state -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
abbrev Frame := Body × ℝ
abbrev Bands := TripleWave × Wave
abbrev Launch := Control × Frame

def read4 (b : Sampler Wave ℝ) : Sampler Bands Frame := ((b.pair b).pair b).pair b

def forget (v : Launch) : Base := (v.1,v.2.1)
def tube := forget ⁻¹' arena

def withAngle (v : Base) : Bands :=
  (force3 v,Reflection.clock (embed v)*((1/2:ℝ) • B₂ v.2.1.1 v.2.1.2))

def force4 := withAngle ∘ forget

theorem forget_cd : ContDiff ℝ ∞ forget := by unfold forget;fun_prop

theorem tube_open : IsOpen tube := arena_open.preimage forget_cd.continuous

theorem force4_cd : ContDiffOn ℝ ∞ force4 tube := by
  have t : ContDiff ℝ ∞ (fun v : Base => (1/2:ℝ) • B₂ v.2.1.1 v.2.1.2) := by
    unfold B₂ R L
    fun_prop
  have s : ContDiffOn ℝ ∞ withAngle arena :=
    force3_cd.prodMk ((clock_cd.comp embed_cd.contDiffOn
      (show MapsTo embed arena Reflection.region from fun _ h => h)).mul t.contDiffOn)
  exact s.comp forget_cd.contDiffOn (fun _ h => h)

def avgVelocity (m : ℝ) (z : Frame) : Frame :=
  (vector m z.1,m*(-z.1.1.2/3))

def instantaneous (m a b : ℝ) (z : Frame) (θ : ℝ) : Frame :=
  (sample m a b z.1.1.1 z.1.1.2 z.1.2 θ,m*(atPhase (B₂ z.1.1.1 z.1.1.2) θ/2))

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.force4_cd
