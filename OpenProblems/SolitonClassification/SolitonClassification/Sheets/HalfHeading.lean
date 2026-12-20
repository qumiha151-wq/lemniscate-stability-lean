import SolitonClassification.Sheets.WaveHeading

/-! # The relative tangent turns by exactly a signed half turn between zeros -/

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
theorem half_heading (θ : ℝ) : waveAngle (θ+span)= -waveAngle θ := by
  have y : atPhase vW (θ+span)= -atPhase vW θ := by
    rw [span,←flip_at,flip_v,at_neg]
  rw [at_v,at_v] at y
  rw [waveAngle,waveAngle,y,arcsin_neg]

theorem Zero.unit {θ : ℝ} (h : Zero θ) :
    atPhase vW θ=1 ∨ atPhase vW θ= -1 := by
  have b := oval (θ+crest)
  rw [Zero,U,at_scale,at_m] at h
  rw [(mul_eq_zero.mp h).resolve_left (by positivity)] at b
  rw [at_v]
  exact sq_eq_one_iff.mp (by simpa using b)

theorem Zero.turn {θ : ℝ} (h : Zero θ) :
    waveAngle (θ+span)-waveAngle θ=π*atPhase vW θ := by
  rw [half_heading,waveAngle,←at_v]
  rcases h.unit with a|a <;> rw [a] <;> norm_num [arcsin_neg]
  ring

def probeAt (θ t : ℝ) := span*t+θ
def readU (θ t : ℝ) := atPhase U (probeAt θ t)
def readCos (θ t : ℝ) := atPhase Selected.u (probeAt θ t)
def readV (θ t : ℝ) := atPhase vW (probeAt θ t)

theorem shift_U (θ t : ℝ) : readU (θ+span) t= -readU θ t := by
  rw [readU,readU,probeAt,probeAt,←add_assoc,span,←flip_at,flip_U,at_neg]

theorem shift_C (θ t : ℝ) : readCos (θ+span) t=readCos θ t := by
  rw [readCos,readCos,probeAt,probeAt,←add_assoc,span,←flip_at,flip_u]

theorem shift_V (θ t : ℝ) : readV (θ+span) t= -readV θ t := by
  rw [readV,readV,probeAt,probeAt,←add_assoc,span,←flip_at,flip_v,at_neg]
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Zero.turn
