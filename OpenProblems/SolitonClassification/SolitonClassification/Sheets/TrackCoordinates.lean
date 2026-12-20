import SolitonClassification.Sheets.ResetOscillator

/-! # Both orientations of a physical arc in one real coordinate system -/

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

open LocalArc

def alongSpeed (v δ t : ℝ) := cos δ*M t^2+v*sin δ*V t
def acrossSpeed (v δ t : ℝ) := cos δ*V t-v*sin δ*M t^2

def planeTrack (v : ℝ) (F : ℝ → ℂ) : Track :=
  ⟨fun t => (F t).re,fun t => -v*(F t).im⟩

theorem track_velocity {v t δ b : ℝ} {F : ℝ → ℂ} (k : Sign v)
    (h : HasDerivAt F (b • (spin δ*((M t:ℂ)^2-Complex.I*((v:ℂ)*↑(V t))))) t) :
    HasDerivAt (planeTrack v F).X (b*alongSpeed v δ t) t ∧
    HasDerivAt (planeTrack v F).Y (b*acrossSpeed v δ t) t := by
  constructor
  · apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).congr_deriv
    simp [Complex.real_smul,spin,alongSpeed,pow_two]
    left
    ring
  · apply (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h)).const_mul (-v)).congr_deriv
    simp [Complex.real_smul,spin,acrossSpeed,pow_two]
    rcases k with rfl|rfl <;> ring

namespace LocalArc.Track

def reverse (f : Track) : Track :=
  ⟨fun x => -f.X (-x),fun x => -f.Y (-x)⟩

theorem reverse_d {f : ℝ → ℝ} {a s : ℝ} (h : HasDerivAt f a (-s)) :
    HasDerivAt (fun x => -f (-x)) a s := by
  simpa only [Function.comp_def,mul_neg,mul_one,neg_neg] using!
    (h.comp s (hasDerivAt_id' s).neg).neg

end LocalArc.Track

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.track_velocity
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Track.reverse_d
