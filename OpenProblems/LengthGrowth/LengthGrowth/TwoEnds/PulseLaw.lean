import LengthGrowth.TwoEnds.PulseTime

/-! # The spatial and temporal rows produce precisely the calibrated source -/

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

def fields : Targets →L[ℝ] Fields := V.X.prod Q.T

theorem regular (hl : 5 ≤ l) (hw : 0 ≤ a.w) (z : Targets) :
    ArmRegular l a.w η (V.fields Q z) :=
  ⟨V.real z,rate_real Q z,V.spatial hl hw z,V.temporal Q (by linarith) hw z,
    V.support (by linarith) hw z,rate_support Q (by linarith) z⟩

theorem point_law (z : Targets) (t x : ℝ) :
    rateWave p W z t x -
      applyJet (-a.w) (fun i : Fin 5 => castWave p W z i t x) =
    shiftForce a l η p.offset W.first W.second z t x := by
  simp [rateWave,modeTime,applyJet,castWave,wave,Join.modeJet,shiftForce,fastDrift,fastSpace,
    driftTerm,movingError,spaceTerm,timeTerm,fastTime]
  ring

theorem reference (K : ArmModel a) (hl : 5 ≤ l) (hw : 0 ≤ a.w)
    (F : PulseSource p W) (z : Targets) :
    ArmReference K l (F.F z) (V.fields Q z) := by
  filter_upwards [V.isolated K hl hw z,ae_all_iff.mpr (V.reads z),Q.reads z,F.formula z]
    with t h s u r
  filter_upwards [h,ae_all_iff.mpr s,u,r] with x hx hs hu hr _
  change (Q.T z t x - (applyJet (-a.w) (fun i => V.X z i t x) +
    (core (lengthAt l a.w t) x : ℂ) * K.T (lowField (V.X z) t) x)).re = _
  rw [hx,add_zero,hu,funext hs,point_law,hr]

end PulseRows
end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.regular
#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.point_law
#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.reference
