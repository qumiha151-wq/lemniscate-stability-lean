import Migration.FluxClosure
import Migration.FluxFloor

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace AngularPiece

open Laurent
variable (p : AngularPiece)

open Twin

/-- A is the spacetime RMS of S times the angle error, or an upper
bound. Incoming controls the length of the missing chord divided by
the parameter period, before crossing this row in forward time. -/
structure Account where
  A : ℝ
  G : ℝ
  V : ℝ
  W : ℝ
  J : ℝ
  incoming : ℝ

def Account.outgoing (b : Account) (j : ℕ) := b.incoming + (row j).E.cap*b.A

def Account.correction (b : Account) := b.G * shapeLoad b.V b.W b.J

/-- Only scalar inequalities. No time evolution or trigonometric
direction is part of this test. -/
structure Fits (b : Account) (S : ℝ) (j : ℕ) : Prop where
  pos : 0 < b.A
  small : b.G ≤ 1/100
  ng : 0 ≤ b.G
  balance : b.outgoing j ≤ (row j).E.baseRadius * b.G
  fee : (row j).E.cap^3 * (1+b.G) * (b.A+S*b.correction)^2 ≤
    (5/4)^2 * Panel.load (453-j)^2

structure Linked (b : ℕ → Account) : Prop where
  start : 8*31/10^34 ≤ (b 453).incoming
  step : ∀ i < 453, (b (i+1)).outgoing (i+1) ≤ (b i).incoming

structure Inputs (b : Account) : Prop where
  rms : p.S * (∫ s in (0:ℝ)..p.S, p.defectSize s ^ 2) ≤ b.A^2
  v : ∀ s ∈ Icc 0 p.S, ∀ x ∈ Icc 0 period, |iteratedDeriv 1 (p.f s) x| ≤ b.V
  w : ∀ s ∈ Icc 0 p.S, ∀ x ∈ Icc 0 period, |iteratedDeriv 2 (p.f s) x| ≤ b.W
  j : ∀ s ∈ Icc 0 p.S, ∀ x ∈ Icc 0 period, |iteratedDeriv 3 (p.f s) x| ≤ b.J

variable {p} {b : Account}

theorem Inputs.correction_nonneg (u : p.Inputs b) {i : ℕ} (f : Fits b p.S i) :
    0 ≤ b.correction := by
  have s : (0:ℝ) ∈ Icc 0 p.S := ⟨le_rfl,p.size.le⟩
  have x : (0:ℝ) ∈ Icc 0 period := ⟨le_rfl,period_pos.le⟩
  have n := (abs_nonneg _).trans (u.v 0 s 0 x)
  have m := (abs_nonneg _).trans (u.w 0 s 0 x)
  have l := (abs_nonneg _).trans (u.j 0 s 0 x)
  have g := f.ng
  unfold Account.correction shapeLoad
  positivity

theorem Inputs.transfer (u : p.Inputs b) {i : ℕ} (f : Fits b p.S i) (d : Datum)
    (start : ‖p.weightedMean d p.S‖ ≤ b.incoming)
    (upper : ∀ s ∈ Icc 0 p.S, p.radius d s ≤ (row i).E.cap)
    (lower : ∀ s ∈ Icc 0 p.S, (row i).E.baseRadius ≤ p.radius d s)
    (s : ℝ) (hs : s ∈ Icc 0 p.S) :
    ‖p.weightedMean d s‖ ≤ b.outgoing i ∧ ‖centreDir p.f s‖ ≤ b.G := by
  have a : ‖p.weightedMean d s‖ ≤ b.outgoing i :=
    (p.weighted_bound d f.pos u.rms upper hs).trans (add_le_add start le_rfl)
  refine ⟨a,?_⟩
  have e := (a.trans f.balance).trans (mul_le_mul_of_nonneg_right (lower s hs) f.ng)
  rw [weightedMean,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p.radius_pos d s)] at e
  exact le_of_mul_le_mul_left e (p.radius_pos d s)

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Inputs.correction_nonneg
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Inputs.transfer
