import LengthGrowth.TwoEnds.InitialResponse
import LengthGrowth.ActualFlow.ReadMode
import LengthGrowth.ActualFlow.GateMain

/-! # Two smooth terminal controls with exact normalization and small transport residual -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {P : Loads → PairFields → Prop}

variable {S : Loads →L[ℝ] PairFields}
variable (p : Side a l D) (q : Side a m D)

structure Pulses (l M N w η : ℝ) where
  first : ℝ → ℝ
  second : ℝ → ℝ
  modes : Modes l M N w η first second
  smoothFirst : ContDiff ℝ ∞ first
  smoothSecond : ContDiff ℝ ∞ second

theorem pulses (hw : 0 ≤ w) (k : w ≤ 1) (hη : η ≤ 1/8) :
    ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧ ∀ l, 1 ≤ l → Nonempty (Pulses l M N w η) := by
  obtain ⟨M,N,b,d,h⟩ := smooth_controls
  refine ⟨M,N,b,d,fun l hl => ?_⟩
  obtain ⟨ψ,φ,u,v,x,y⟩ := h l hl
  exact ⟨ψ,φ,⟨u,v,u.control hl hw k hη,v.control hl hw k hη⟩,x,y⟩

variable (W : Pulses l M N a.w η)

theorem measured_start (hl : 1 ≤ l) (d : 0 ≤ D) (u : LowJet) (z : Targets) :
    observables l (weight l (truncated a l))
      (startFn l a.w p.offset W.first W.second u z) = p.diff.B (u 0) + z := by
  obtain ⟨x,y⟩ := exact_columns W.modes.mass W.modes.normalized p.sensor.circle a.w
  obtain ⟨J,_,e⟩ := measured hl _ p.sensor.cont d p.sensor.size W.first W.second
    W.modes.mass.smooth W.modes.normalized.smooth x y
  have h := e u 0
  have b : startFn l a.w p.offset W.first W.second u 0 = re (u 0) := by
    funext r
    simp [startFn,re]
  rw [b,add_zero] at h
  rw [e,← h,p.diff.formula]
  rfl

structure PulseSource where
  F : Targets →L[ℝ] Forcing
  bound : ‖F‖ ≤ price D M N / (l * sqrt l)
  formula : ∀ z, Reads (F z) (shiftForce a l η p.offset W.first W.second z)

theorem pulse_source (hl : 1 ≤ l) (hw : 0 ≤ a.w) (d : 0 ≤ D) (b : 0 ≤ M) (c : 0 ≤ N) :
    Nonempty (PulseSource p W) := by
  obtain ⟨g,j,u,v,e,f⟩ := force_pair hl hw W.modes.mass W.modes.normalized
    W.modes.fast W.modes.slow
  have o := center_bound hl p.sensor.size p.sensor.circle
  exact ⟨columns p.offset g j,price_bound hl d b c o u v,pair_reads e f p.offset⟩

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.pulses
#print axioms LengthGrowth.TwoEnds.Closing.measured_start
#print axioms LengthGrowth.TwoEnds.Closing.pulse_source
