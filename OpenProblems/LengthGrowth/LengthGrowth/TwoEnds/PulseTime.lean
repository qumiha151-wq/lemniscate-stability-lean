import LengthGrowth.TwoEnds.SmoothWeak

/-! # The weighted pulse satisfies the time law with the physical rate -/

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

variable (W : Pulses l M N a.w η)

variable {i : ℕ} {t x : ℝ} {z : Targets}

namespace PulseRows
variable {p : Side a l D} {W : Pulses l M N a.w η} {kη : η < 1/8}
variable (V : PulseRows p W kη)
variable (Q : Rates p W)

theorem derivative (z : Targets) (t x : ℝ) :
    HasDerivAt (fun r => castWave p W z 0 r x)
      (rateWave p W z t x + (η:ℂ) * castWave p W z 0 t x) t := by
  have d := ((hasDerivAt_id' t).const_mul η).exp
  have j := (d.mul (W.modes.time_deriv p.offset z t x)).ofReal_comp
  convert j using 1
  · rfl
  unfold rateWave castWave wave
  push_cast
  ring

theorem temporal (hl : 1 ≤ l) (hw : 0 ≤ a.w) (z : Targets) :
    WeakOn l a.w η (V.X z 0) (Q.T z) := by
  have h : Continuous (Function.uncurry (rateWave p W z)) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).rexp.mul
      (W.modes.time_cont p.offset z))
  exact smooth_weak (u := castWave p W z 0) hl hw (Complex.continuous_ofReal.comp (wave_cont p W z (by decide : 0 ≤ 4)))
    h (derivative (p := p) (W := W) z) (V.reads z 0) (Q.reads z)

theorem rate_real (z : Targets) : Edge.realLoad (Q.T z) = Q.T z := by
  apply Edge.realLoad_eq
  filter_upwards [Q.reads z] with t ht
  apply half_real.mpr
  filter_upwards [ht] with x hx
  rw [hx,rateWave,Complex.ofReal_re]

theorem rate_support (hl : 1 ≤ l) (z : Targets) :
    Supported (lengthAt l a.w) (Q.T z) := by
  filter_upwards [Q.reads z,half_pos] with t h ht
  filter_upwards [h] with x e hx
  rw [lengthAt,max_eq_left ht.le] at hx
  obtain ⟨b,c⟩ := rate_outside W hl t x hx
  rw [e,rateWave,modeTime,b,c]
  simp

end PulseRows
end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.derivative
#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.temporal
#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.rate_support
