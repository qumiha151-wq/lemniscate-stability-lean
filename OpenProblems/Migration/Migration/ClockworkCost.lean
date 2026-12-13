import Migration.ClockworkWindow
import Migration.ClockworkVariation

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


namespace Panel

open Evolution HeightWeight

/-- The integrated source budget does not depend on where the observation
is made, or on which partial interval of launches is compared. -/
def Paid (P : Panel) (E d : ℝ) : Prop :=
  P.Bending ∧ 0 ≤ d ∧ P.integralMass * Real.exp E ≤ d^2

theorem paid_allowance (P : Panel) (cap : P.Bending) {j : ℕ} (hj : j < 454)
    {E : ℝ} (rate : E ≤ ceilingRate j)
    (src : P.integralMass ≤ (5/4)^2 * (period * load (453-j)^2)) :
    P.Paid E (allowance j) := by
  refine ⟨cap,by unfold allowance cost; positivity,?_⟩
  have h : Real.exp E ≤ ((2:ℝ)^levels j)^2 := by
    rw [← Real.exp_log (by positivity : (0:ℝ)<2), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      Real.exp_le_exp]
    push_cast
    refine rate.trans ?_
    unfold ceilingRate
    have hl : (693:ℝ)/1000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    calc
      _ ≤ 2 * Real.log 2 * (levels j : ℝ) := by gcongr
      _ = _ := by ring
  have q := src.trans (mul_le_mul_of_nonneg_left (load_physical hj) (sq_nonneg _))
  rw [← mul_pow] at q
  exact (mul_le_mul q h (Real.exp_pos _).le (sq_nonneg _)).trans_eq
    (by rw [← mul_pow,mul_assoc,div_mul_cancel₀ _ (by positivity)]; rfl)

variable {P : Panel} {E d : ℝ}

theorem Paid.path (p : P.Paid E d) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Icc 0 P.S) ∧
      (∀ a ∈ Ioo 0 P.S, DifferentiableAt ℝ L a) ∧
      (∀ a ∈ Ioo 0 P.S, 0 ≤ deriv L a) ∧
      (∀ a ∈ Ioo 0 P.S, P.loadMass a * Real.exp E ≤ (deriv L a)^2) ∧
      L P.S - L 0 ≤ d := by
  have dc := (contDiff_infty_iff_deriv.mp P.st).2.continuous
  obtain ⟨c,n⟩ := raw_continuous P.sf P.sr P.sb P.pf P.hr P.small dc.continuousOn
  have cf : ContinuousOn (fun a => P.loadMass a * Real.exp E) (Icc 0 P.S) :=
    c.mul continuousOn_const
  exact rms_budget P.size p.2.1 cf
    (fun a ha => mul_nonneg (n a ha) (Real.exp_pos _).le) (by
      rw [intervalIntegral.integral_mul_const,←mul_assoc]
      exact p.2.2)

theorem partial_mass {a T : ℝ} (ha : a ∈ Ioo 0 P.S) (lo : 0 ≤ T) (hi : T ≤ P.t a)
    (w : Windows (P.orbit a) (P.t a) E) :
    Evolution.mass P.run.B (deriv P.t a) a (P.t a-T) ≤ P.loadMass a * Real.exp E := by
  obtain ⟨e,he,cut⟩ := shorten w (t:=P.t a-T) ⟨sub_nonneg.mpr hi,sub_le_self _ lo⟩
  have et : P.t ∘ P.run.χ =ᶠ[𝓝 a] P.t :=
    (P.run.local_id a (Ioo_subset_Icc_self ha)).mono fun _ h => congrArg P.t h
  have h := P.run.flows.mass_windows P.run.data.phase P.run.data.scale P.run.data.origin
    P.run.data.pos P.run.data.periodic_phase P.run.data.periodic_curve P.run.data.velocity
    a (deriv (P.t ∘ P.run.χ) a) cut
  rw [P.mass (Ioo_subset_Icc_self ha),et.deriv_eq] at h
  have dc := (contDiff_infty_iff_deriv.mp P.st).2.continuous
  have n := (raw_continuous P.sf P.sr P.sb P.pf P.hr P.small dc.continuousOn).2
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (n a (Ioo_subset_Icc_self ha)))

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.paid_allowance
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Paid.path
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.partial_mass
