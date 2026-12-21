import LengthGrowth.TwoEnds.PulseReading

/-! # Complete control solution with an inverse square root length bound -/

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

def factor (D M N : ℝ) (k : η < 1/8) := height D M N * (duration k + 10)

theorem factor_nn (d : 0 ≤ D) (b : 0 ≤ M) (c : 0 ≤ N) (k : η < 1/8) :
    0 ≤ factor D M N k := by
  have h := height_nn d b c
  unfold factor duration
  positivity

theorem estimate (d : 0 ≤ D) (b : 0 ≤ M) (c : 0 ≤ N) (z : Targets) :
    Estimate (V.fields Q z) (factor D M N kη * (‖z‖ / sqrt l)) := by
  obtain ⟨h,r⟩ := V.follows z (Q.T z)
  refine ⟨V.low z,h,r,fun t i => ?_⟩
  change ‖V.X z i‖ + ‖Q.T z‖ + ‖V.low z t‖ ≤ _
  refine (add_le_add (add_le_add (V.row_norm z i)
    (Q.T.le_of_opNorm_le Q.bound z)) (V.low_bound d b c z t)).trans_eq ?_
  unfold factor
  ring

end PulseRows

open PulseRows

structure Correction (K : ArmModel a) (F : PulseSource p W) (B : ℝ) where
  X : Targets →L[ℝ] Fields
  U : Targets → ℝ → LowJet
  path : ∀ z, Follows (X z) (U z)
  regular : ∀ z, ArmRegular l a.w η (X z)
  center : ∀ z, ∀ᵐ t ∂half, ∀ i, boundary (sectionJet (X z).1 t) i = 0
  law : ∀ z, ArmReference K l (F.F z) (X z)
  target : ∀ z, p.diff.B (U z 0 0) = z
  bound : ∀ z, Estimate (X z) (B * (‖z‖ / sqrt l))

theorem correction (K : ArmModel a) (F : PulseSource p W) (hl : 5 ≤ l)
    (hw : 0 ≤ a.w) (hu : a.w ≤ 1) (d : 0 ≤ D) (b : 0 ≤ M) (c : 0 ≤ N)
    (h : η < 1/8) : Nonempty (Correction p W K F (factor D M N h)) := by
  have e : 1 ≤ l := by linarith
  obtain ⟨V⟩ := pulse_rows p W e hw hu d b c h
  obtain ⟨Q⟩ := rates p W e hw b c
  exact ⟨V.fields Q,V.low,fun z => V.follows z (Q.T z),V.regular Q hl hw,V.origin hl hw,
    V.reference Q K hl hw F,V.reading e d,V.estimate Q d b c⟩

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.estimate
#print axioms LengthGrowth.TwoEnds.Closing.correction
